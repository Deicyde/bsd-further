#!/usr/bin/env python3
"""rm_variables.py TREE [--apply] [--keep FILE] [--list FILE]

Remove `variable` commands whose variables the rest of the file never names.

A section variable that is not an instance enters a declaration only when the declaration (or an `include`)
names it.  So a `variable` command goes when
  * every binder on it is a named one: (a b : T), {a : T} or ⦃a : T⦄, with no instance binder [..];
  * none of its names occurs again in the file after the command, as a whole identifier (an occurrence inside
    a longer name does not count; one after a dot or before a dot does, to stay on the safe side).
The command may run over several lines; lines that continue it are indented.  A blank line that would end up
next to another blank line goes too.  Whether the file still compiles is for the build to say (a variable can be
named by a later file only through a declaration, so only this file can break).
"""
import os, re, sys

IDCH = "_'!?"


def is_id(ch):
    return ch.isalnum() or ch in IDCH


def occurs(name, text):
    i = text.find(name)
    n = len(name)
    while i >= 0:
        a = text[i - 1] if i > 0 else ' '
        b = text[i + n] if i + n < len(text) else ' '
        if not is_id(a) and not is_id(b):
            return True
        i = text.find(name, i + 1)
    return False


OPEN = {'(': ')', '{': '}', '⦃': '⦄', '[': ']'}


def binders(body):
    """Top-level bracket groups of a variable command, or None if anything else is there."""
    out, i, n = [], 0, len(body)
    while i < n:
        ch = body[i]
        if ch.isspace():
            i += 1; continue
        if ch not in OPEN:
            return None
        depth, j = 0, i
        stack = []
        while j < n:
            c = body[j]
            if c in OPEN:
                stack.append(OPEN[c])
            elif stack and c == stack[-1]:
                stack.pop()
                if not stack:
                    break
            j += 1
        if j >= n:
            return None
        out.append((ch, body[i + 1:j]))
        i = j + 1
    return out


def names_of(kind, inner):
    if kind == '[':
        return None
    # names are before the first top-level colon
    depth = 0
    for k, c in enumerate(inner):
        if c in '([{⦃':
            depth += 1
        elif c in ')]}⦄':
            depth -= 1
        elif c == ':' and depth == 0 and inner[k:k + 2] != ':=':
            ns = inner[:k].split()
            if not ns or any(not all(is_id(ch) or ch == '.' for ch in x) or x == '_' for x in ns):
                return None
            return ns
    return None            # no type given: a binder update such as {x}; leave it


def main():
    a = sys.argv[1:]
    tree = a[0]
    apply = '--apply' in a
    keep = set()
    if '--keep' in a:
        keep = {l.strip() for l in open(a[a.index('--keep') + 1]) if l.strip()}
    lst = open(a[a.index('--list') + 1], 'w') if '--list' in a else None
    nfiles = ncmds = nlines = nblank = total = 0
    for root, _, fs in os.walk(os.path.join(tree, 'OAI')):
        for fn in fs:
            if not fn.endswith('.lean'):
                continue
            p = os.path.join(root, fn)
            rel = os.path.relpath(p, tree)
            if rel in keep:
                continue
            with open(p, encoding='utf-8') as f:
                ls = f.readlines()
            drop = set()
            i = 0
            while i < len(ls):
                l = ls[i]
                if l.startswith('variable ') or l.rstrip('\n') == 'variable':
                    j = i + 1
                    while j < len(ls) and ls[j].strip() != '' and ls[j][0] in ' \t':
                        j += 1
                    total += 1
                    body = ''.join(ls[i:j])[len('variable'):]
                    if '--' not in body and '/-' not in body:
                        bs = binders(body)
                        if bs:
                            ok, names = True, []
                            for kind, inner in bs:
                                ns = names_of(kind, inner)
                                if ns is None:
                                    ok = False; break
                                names += ns
                            if ok and names:
                                rest = ''.join(ls[j:])
                                if not any(occurs(x, rest) for x in names):
                                    drop.update(range(i, j))
                                    ncmds += 1
                                    if lst:
                                        lst.write(f'{rel}\t{i + 1}\t{j}\t{" ".join(names)}\n')
                    i = j
                else:
                    i += 1
            if not drop:
                continue
            out, b = [], 0
            for k, l in enumerate(ls):
                if k in drop:
                    continue
                if l.strip() == '' and out and out[-1].strip() == '' and (k - 1) in drop:
                    b += 1; continue
                out.append(l)
            nfiles += 1; nlines += len(drop); nblank += b
            if apply:
                with open(p, 'w', encoding='utf-8') as f:
                    f.writelines(out)
    print(f'{total} variable commands; {nfiles} files, {ncmds} commands, {nlines} lines, {nblank} blank lines'
          + ('' if apply else ' (dry run)'))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""rm_options.py TREE [--apply] [--keep FILE] [--only NAME[,NAME...]] [--list FILE]

Remove `set_option` lines that only raise a limit, switch a backward-compatibility option or silence a linter.
Whether a module still compiles without its line is for the build to say: run the build with keep-going and put
the lines back in the modules that fail (--keep FILE lists paths that must not be edited).

A line goes when it holds the whole command and nothing else:
    set_option NAME VALUE            or            set_option NAME VALUE in
with NAME one of the options below.  `set_option autoImplicit false` goes too (the package sets it), unless the
file also switches the option on.  A blank line that would end up next to another blank line, or at the very
start of the remaining text, goes too.

--only    restrict to these option names
--list    write "path<TAB>option<TAB>count" for every edited file
"""
import os, re, sys

NAMES = [
    'synthInstance.maxSize', 'synthInstance.maxHeartbeats', 'maxHeartbeats', 'maxRecDepth',
    'backward.isDefEq.respectTransparency', 'backward.inferInstanceAs.wrap.reuseSubInstances',
    'allowUnsafeReducibility',
    'linter.unusedSectionVars', 'linter.unusedVariables', 'linter.unusedSimpArgs',
]
PAT = re.compile(r'^\s*set_option\s+([A-Za-z0-9_.]+)\s+(\S+)(\s+in)?\s*$')


def main():
    a = sys.argv[1:]
    tree = a[0]
    apply = '--apply' in a
    keep = set()
    if '--keep' in a:
        keep = {l.strip() for l in open(a[a.index('--keep') + 1]) if l.strip()}
    names = set(NAMES)
    if '--only' in a:
        names = set(a[a.index('--only') + 1].split(','))
    lst = open(a[a.index('--list') + 1], 'w') if '--list' in a else None
    files = removed = blanks = 0
    per = {}
    for root, _, fs in os.walk(os.path.join(tree, 'OAI')):
        for n in fs:
            if not n.endswith('.lean'):
                continue
            p = os.path.join(root, n)
            rel = os.path.relpath(p, tree)
            if rel in keep:
                continue
            with open(p, encoding='utf-8') as f:
                ls = f.readlines()
            auto_on = any(l.strip().startswith('set_option autoImplicit true') for l in ls)
            out, i, k, b, mine = [], 0, 0, 0, {}
            while i < len(ls):
                m = PAT.match(ls[i])
                hit = None
                if m:
                    if m.group(1) in names:
                        hit = m.group(1)
                    elif m.group(1) == 'autoImplicit' and m.group(2) == 'false' and not m.group(3) \
                            and not auto_on and ('autoImplicit' in names or '--only' not in a):
                        hit = 'autoImplicit'
                if hit:
                    k += 1
                    mine[hit] = mine.get(hit, 0) + 1
                    nxt = ls[i + 1] if i + 1 < len(ls) else ''
                    if (not out or out[-1].strip() == '') and nxt.strip() == '' and i + 1 < len(ls):
                        i += 1
                        b += 1
                else:
                    out.append(ls[i])
                i += 1
            if not k:
                continue
            files += 1; removed += k; blanks += b
            for o, c in mine.items():
                per[o] = per.get(o, 0) + c
                if lst:
                    lst.write(f'{rel}\t{o}\t{c}\n')
            if apply:
                with open(p, 'w', encoding='utf-8') as f:
                    f.writelines(out)
    print(f'{files} files, {removed} option lines, {blanks} blank lines' + ('' if apply else ' (dry run)'))
    for o in sorted(per, key=lambda o: -per[o]):
        print(f'  {per[o]:6d}  {o}')


if __name__ == '__main__':
    main()

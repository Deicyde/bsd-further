#!/usr/bin/env python3
"""Three-way merge that also settles the conflicts plain merging leaves when one side only deleted lines.

merge(ours, base, theirs) -> (text, unresolved)   all arguments and the text are lists of lines

Inside a conflict, if one side is the base with lines taken out, the other side's version is used with those
lines taken out as well; a replacement the other side made is kept only when none of the lines it replaces
was deleted, and dropped when all of them were.  Anything else stays a conflict and counts as unresolved.
"""
import difflib, os, subprocess, sys, tempfile

def deleted(base, side):
    """Indices of base lines missing from side, or None when side is not base with lines taken out."""
    sm = difflib.SequenceMatcher(None, base, side, autojunk=False)
    gone = set()
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == 'delete':
            gone.update(range(i1, i2))
        elif tag != 'equal':
            return None
    return gone

def settle(a, base, b):
    """a: the side that only deleted; b: the other side.  Returns lines or None."""
    gone = deleted(base, a)
    if gone is None:
        return None
    out = []
    sm = difflib.SequenceMatcher(None, base, b, autojunk=False)
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == 'equal':
            out += [base[i] for i in range(i1, i2) if i not in gone]
        elif tag == 'delete':
            pass
        elif tag == 'replace':
            k = sum(1 for i in range(i1, i2) if i in gone)
            if k == 0:
                out += b[j1:j2]
            elif k < i2 - i1:
                return None
        else:  # insert before base[i1]
            before = i1 - 1 in gone if i1 > 0 else True
            after = i1 in gone if i1 < len(base) else True
            if not (before and after):
                out += b[j1:j2]
    return out

def merge(ours, base, theirs):
    d = tempfile.mkdtemp(prefix='mergedel-')
    paths = {}
    for name, lines in (('ours', ours), ('base', base), ('theirs', theirs)):
        paths[name] = os.path.join(d, name)
        with open(paths[name], 'w', encoding='utf-8') as f:
            f.writelines(lines)
    r = subprocess.run(['git', 'merge-file', '-p', '--diff3', '-L', 'ours', '-L', 'base', '-L', 'theirs',
                        paths['ours'], paths['base'], paths['theirs']], capture_output=True, text=True)
    for p in paths.values():
        os.remove(p)
    os.rmdir(d)
    out, unresolved = [], 0
    state, o, b, t = None, [], [], []
    for line in r.stdout.splitlines(keepends=True):
        if state is None:
            if line.startswith('<<<<<<< ours'):
                state, o, b, t = 'o', [], [], []
            else:
                out.append(line)
        elif state == 'o':
            if line.startswith('||||||| base'): state = 'b'
            else: o.append(line)
        elif state == 'b':
            if line.startswith('======='): state = 't'
            else: b.append(line)
        else:
            if line.startswith('>>>>>>> theirs'):
                res = settle(o, b, t)
                if res is None:
                    res = settle(t, b, o)
                if res is None:
                    unresolved += 1
                    res = o
                out += res
                state = None
            else:
                t.append(line)
    return out, unresolved

if __name__ == '__main__':
    rd = lambda p: open(p, encoding='utf-8').readlines()
    text, n = merge(rd(sys.argv[1]), rd(sys.argv[2]), rd(sys.argv[3]))
    sys.stdout.writelines(text)
    sys.exit(1 if n else 0)

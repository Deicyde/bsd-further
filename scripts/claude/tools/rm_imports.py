#!/usr/bin/env python3
"""rm_imports.py TREE [--apply] [--keep FILE] [--list FILE]

Remove import lines that another import of the same module already provides.

In a `module` file, `import Y` and `public import Y` both bring in everything Y imports publicly, and so on down
the chain of public imports.  So a line for X can go when another line of the same file names a Y from which X is
reached through public imports only:
    `import X`          goes if such a Y is imported in any plain way (`import Y` or `public import Y`);
    `public import X`   goes only if such a Y is itself a `public import`, so that importers of this file still
                        get X.
Lines with `all` or `meta` are neither removed nor used as the reason for a removal.  Files that are not `module`
files are left alone.  Only the project's own import graph is read: a Mathlib module counts as reached when some
project module on the public chain names it directly.

The set of modules a file loads does not change, only the order in which they are first named.  The build is the
judge of the result (--keep FILE lists paths that must not be edited).
--list writes "path<TAB>removed line" for every removal.
"""
import os, re, sys

IMP = re.compile(r'^(\s*)(public\s+|private\s+)?(meta\s+)?import\s+(all\s+)?([A-Za-z0-9_.«»\']+)\s*$')


def main():
    a = sys.argv[1:]
    tree = a[0]
    apply = '--apply' in a
    keep = set()
    if '--keep' in a:
        keep = {l.strip() for l in open(a[a.index('--keep') + 1]) if l.strip()}
    lst = open(a[a.index('--list') + 1], 'w') if '--list' in a else None

    files = {}                     # module -> (path, lines, [(index, public, plain, target)], is_module)
    for root, _, fs in os.walk(os.path.join(tree, 'OAI')):
        for n in fs:
            if not n.endswith('.lean'):
                continue
            p = os.path.join(root, n)
            rel = os.path.relpath(p, tree)
            mod = rel[:-5].replace('/', '.')
            with open(p, encoding='utf-8') as f:
                ls = f.readlines()
            imps = []
            is_module = False
            in_comment = 0
            for i, l in enumerate(ls):
                s = l.strip()
                if in_comment:
                    in_comment += s.count('/-') - s.count('-/')
                    in_comment = max(in_comment, 0)
                    continue
                if s.startswith('/-'):
                    in_comment = s.count('/-') - s.count('-/')
                    in_comment = max(in_comment, 0)
                    continue
                if s == '' or s.startswith('--'):
                    continue
                if s == 'module':
                    is_module = True
                    continue
                m = IMP.match(l)
                if not m:
                    break                      # the header is over
                public = bool(m.group(2)) and m.group(2).strip() == 'public'
                plain = not m.group(3) and not m.group(4) and (not m.group(2) or public)
                imps.append((i, public, plain, m.group(5)))
            files[mod] = (rel, ls, imps, is_module)

    # public closure over the project's graph: pub[m] = everything reached from m by public plain imports
    pub = {}

    def closure(m):
        if m in pub:
            return pub[m]
        pub[m] = set()                         # guards against a cycle; there is none in a tree that builds
        out = set()
        if m in files:
            for _, public, plain, t in files[m][2]:
                if public and plain:
                    out.add(t)
                    out |= closure(t)
        pub[m] = out
        return out

    sys.setrecursionlimit(100000)
    nfiles = nlines = nblank = 0
    kinds = {'import': 0, 'public import': 0}
    targets = {'OAI': 0, 'other': 0}
    for mod, (rel, ls, imps, is_module) in files.items():
        if not is_module or rel in keep:
            continue
        drop = []
        for i, public, plain, t in imps:
            if not plain:
                continue
            for j, public2, plain2, y in imps:
                if j == i or not plain2 or y == t:
                    continue
                if public and not public2:
                    continue
                if t in closure(y):
                    drop.append(i)
                    kinds['public import' if public else 'import'] += 1
                    targets['OAI' if t.startswith('OAI.') else 'other'] += 1
                    if lst:
                        lst.write(f'{rel}\t{ls[i].strip()}\tvia {y}\n')
                    break
        # the same module named twice
        seen = {}
        for i, public, plain, t in imps:
            if not plain or i in drop:
                continue
            if t in seen and (seen[t] or not public):
                drop.append(i)
                kinds['public import' if public else 'import'] += 1
                targets['OAI' if t.startswith('OAI.') else 'other'] += 1
                if lst:
                    lst.write(f'{rel}\t{ls[i].strip()}\ttwice\n')
            else:
                seen[t] = public or seen.get(t, False)
        if not drop:
            continue
        nfiles += 1; nlines += len(drop)
        if apply:
            d = set(drop)
            with open(os.path.join(tree, rel), 'w', encoding='utf-8') as f:
                f.writelines(l for i, l in enumerate(ls) if i not in d)
    print(f'{nfiles} files, {nlines} import lines' + ('' if apply else ' (dry run)'))
    print(f'  {kinds}  {targets}')


if __name__ == '__main__':
    main()

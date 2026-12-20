#!/usr/bin/env python3
"""rm_dead.py TREE FINDINGS_DIR [--apply] [--keep FILE] [--only FILE] [--list FILE] [--base DIR]

Remove tactic steps that the dead-step linter (tools/lint/DeadSteps.lean) reported: steps whose effect the
finished proof never uses.

FINDINGS_DIR holds the dead-*.tsv files of a lint run over TREE:
  file, first line, first column, last line, last column, syntax kind, names, later mentions (l:c-l:c,...)

A step goes only when
  * it fills whole lines: nothing but blanks before it on its first line and after it on its last line;
  * every later mention of a name it introduced lies inside another step that goes too;
  * its lines are still what the linter saw (the tree may have moved on: the first line must start a tactic at
    the reported column, and TREE is expected to be the linted commit).
Steps nested in a removed step go with it.

--base DIR    the tree the linter saw, when TREE has moved on (lines added or removed elsewhere in the files).
              The steps are chosen on the files of DIR; a step goes from TREE when all its lines are still there
              unchanged, found by a line diff of the two versions.
--keep FILE   paths (one per line) that must not be edited, for example modules that failed to compile after
              an earlier removal.
--only FILE   edit only the paths listed (one per line)
--list FILE   write "path<TAB>first line<TAB>last line<TAB>kind" for every removal

Prints the count, and with --apply rewrites the files.  The compiler is the judge of the result: a later tactic
that searched the context (simp [*], assumption, omega) may behave differently without the step.
"""
import collections, csv, difflib, glob, os, sys


def main():
    a = sys.argv[1:]
    tree, fdir = a[0], a[1]
    apply = '--apply' in a
    keep = set()
    if '--keep' in a:
        keep = {l.strip() for l in open(a[a.index('--keep') + 1]) if l.strip()}
    only = None
    if '--only' in a:
        only = {l.strip() for l in open(a[a.index('--only') + 1]) if l.strip()}
    base = a[a.index('--base') + 1] if '--base' in a else tree
    lst = open(a[a.index('--list') + 1], 'w') if '--list' in a else None
    by_file = collections.defaultdict(list)
    total = 0
    for f in sorted(glob.glob(os.path.join(fdir, 'dead-*.tsv'))):
        for row in csv.reader(open(f, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
            if len(row) < 6:
                continue
            row += [''] * (8 - len(row))
            path, l1, c1, l2, c2, kind, names, refs = row[:8]
            total += 1
            rr = []
            for r in refs.split(','):
                if r:
                    s, _, e = r.partition('-')
                    sl, sc = s.split(':'); el, ec = e.split(':')
                    rr.append((int(sl), int(sc), int(el), int(ec)))
            by_file[path].append((int(l1), int(c1), int(l2), int(c2), kind, names, rr))
    why = collections.Counter()
    kinds = collections.Counter()
    nfiles = nsteps = nlines = 0
    for path in sorted(by_file):
        if path in keep or (only is not None and path not in only):
            why['file is on the keep list'] += len(by_file[path]); continue
        p = os.path.join(tree, path)
        bp = os.path.join(base, path)
        if not os.path.exists(p) or not os.path.exists(bp):
            why['file is gone'] += len(by_file[path]); continue
        with open(bp, encoding='utf-8') as f:
            ls = f.readlines()
        if base != tree:
            with open(p, encoding='utf-8') as f:
                tls = f.readlines()
            to = {}
            for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, ls, tls, autojunk=False).get_opcodes():
                if tag == 'equal':
                    for k in range(i2 - i1):
                        to[i1 + k + 1] = j1 + k + 1
        else:
            tls, to = ls, None
        cand = []
        for (l1, c1, l2, c2, kind, names, rr) in sorted(set((x[0], x[1], x[2], x[3], x[4], x[5], tuple(x[6]))
                                                            for x in by_file[path])):
            if l2 > len(ls) or l1 < 1:
                why['line out of range'] += 1; continue
            first, last = ls[l1 - 1].rstrip('\n'), ls[l2 - 1].rstrip('\n')
            if first[:c1].strip() != '' or len(first) <= c1 or first[c1] == ' ':
                why['does not start its line'] += 1; continue
            if last[c2:].strip() != '':
                why['does not end its line'] += 1; continue
            cand.append((l1, l2, kind, list(rr)))
        # drop steps with a later mention that stays
        changed = True
        while changed:
            changed = False
            cover = [(l1, l2) for l1, l2, _, _ in cand]
            keepc = []
            for l1, l2, kind, rr in cand:
                ok = all(any(x1 <= sl and el <= x2 and not (x1 == l1 and x2 == l2) for x1, x2 in cover)
                         for sl, _, el, _ in rr)
                if ok:
                    keepc.append((l1, l2, kind, rr))
                else:
                    why['a later mention stays'] += 1; changed = True
            cand = keepc
        if not cand:
            continue
        if to is not None:
            # every line of a step must still be there, in one piece
            ok = []
            for c in cand:
                m = [to.get(i) for i in range(c[0], c[1] + 1)]
                if None in m or m != list(range(m[0], m[0] + len(m))):
                    why['its lines changed since the lint'] += 1
                else:
                    ok.append(c)
            cand = ok
            if not cand:
                continue
        gone = set()
        for l1, l2, kind, _ in cand:
            inside = any(x1 <= l1 and l2 <= x2 and (x1, x2) != (l1, l2) for x1, x2, _, _ in cand)
            if not inside:
                nsteps += 1; kinds[kind.split('.')[-1]] += 1
                if lst:
                    lst.write(f'{path}\t{l1}\t{l2}\t{kind}\n')
            gone.update(range(l1, l2 + 1) if to is None else (to[i] for i in range(l1, l2 + 1)))
        nfiles += 1; nlines += len(gone)
        if apply:
            with open(p, 'w', encoding='utf-8') as f:
                f.writelines(l for i, l in enumerate(tls, 1) if i not in gone)
    print(f'{total} findings; {nfiles} files, {nsteps} steps, {nlines} lines' + ('' if apply else ' (dry run)'))
    for k, v in why.most_common():
        print(f'  not removed, {k}: {v}')
    print('  kinds: ' + ', '.join(f'{k} {v}' for k, v in kinds.most_common(12)))


if __name__ == '__main__':
    main()

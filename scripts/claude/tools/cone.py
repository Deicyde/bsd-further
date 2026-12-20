#!/usr/bin/env python3
"""cone.py DOM.tsv.tree TARGET [--list]
Everything the main theorem reaches only through TARGET: per file the declarations and their line ranges."""
import sys, collections
tree, target = sys.argv[1], sys.argv[2]
kids = collections.defaultdict(list); info = {}
for l in open(tree, encoding='utf-8'):
    n, p, m, a, b, k = l.rstrip('\n').split('\t')
    info[n] = (m, int(a), int(b), k)
    if n != p: kids[p].append(n)
if target not in info: sys.exit('unknown declaration: ' + target)
cone = []; st = [target]
while st:
    x = st.pop(); cone.append(x); st.extend(kids.get(x, ()))
byfile = collections.defaultdict(set)
for n in cone:
    m, a, b, k = info[n]
    if a > 0: byfile[m].add((a, b))
tot = 0; rows = []
for m, rs in byfile.items():
    rs = sorted(rs); merged = []
    for a, b in rs:
        if merged and a <= merged[-1][1]: merged[-1][1] = max(merged[-1][1], b)
        else: merged.append([a, b])
    n = sum(b - a + 1 for a, b in merged); tot += n; rows.append((n, m, merged))
rows.sort(reverse=True)
print(f'{target}: {len(cone)} declarations, {tot} lines in {len(rows)} files exist only for it')
for n, m, merged in rows:
    print(f'{n:6d}  {m.replace(".", "/")}.lean  ' + (' '.join(f'{a}-{b}' for a, b in merged) if '--list' in sys.argv else f'({len(merged)} declarations)'))

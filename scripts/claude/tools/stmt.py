#!/usr/bin/env python3
"""For every theorem that dominates many lines: how much has to be defined before it can be stated.

usage: stmt.py SHAPES RANGES DOM OUT.tsv
statement closure = source lines of the definitions, structures and instances reachable from the statement
through statements and definition bodies (never through proofs).
"""
import sys, collections
shapes, ranges, dom, out = sys.argv[1:5]
kind = {}; tc = {}; vc = {}; big = set()
for l in open(shapes, encoding='utf-8'):
    p = l.rstrip('\n').split(' ')
    if p[0] == 'H':
        kind[p[1]] = p[2]; tc[p[1]] = p[5:]
        if p[3] == '0': big.add(p[1])
    elif p[0] == 'V':
        vc[p[1]] = p[3:]
        if p[2] == '0': big.add(p[1])
ctors = collections.defaultdict(list)
for n, k in kind.items():
    if k == 'ctor': ctors[n.rsplit('.', 1)[0]].append(n)
lines = {}; mod = {}
for l in open(ranges, encoding='utf-8'):
    p = l.rstrip('\n').split('\t')
    try: lines[p[5]] = int(p[2]) - int(p[1]) + 1; mod[p[5]] = p[0]
    except Exception: pass
def deps(n):
    d = list(tc.get(n, ()))
    if kind.get(n) != 'thm': d += vc.get(n, ()); d += ctors.get(n, ())
    return d
memo = {}
def closure(n):
    seen = set(); st = list(tc.get(n, ())); unknown = n in big
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x)
        if x in big: unknown = True
        if kind.get(x) == 'thm': continue       # a proof used as a term inside a statement: count it, do not enter
        st.extend(deps(x))
    return seen, unknown
rows = []
for l in open(dom, encoding='utf-8'):
    p = l.rstrip('\n').split('\t')
    try: dl = int(p[0])
    except Exception: continue
    if p[5] != 'thm' or dl < 300: continue
    n = p[6]
    if n not in kind: continue
    seen, unk = closure(n)
    sl = sum(lines.get(x, 0) for x in seen)
    rows.append((dl, sl, len(seen), len(tc[n]), int(p[2]), unk, n, p[7], p[8]))
rows.sort(key=lambda r: (-r[0]))
with open(out, 'w', encoding='utf-8') as f:
    f.write('dominated_lines\tstatement_closure_lines\tclosure_constants\tdirect_constants\town_lines\ttoo_large\tname\twhere\tdominator\n')
    for r in rows: f.write('\t'.join(map(str, r)) + '\n')
print(len(rows), 'theorems with >=300 dominated lines')
small = [r for r in rows if r[1] <= 60 and not r[5]]
print('of these, statement closure <= 60 lines:', len(small), 'dominated lines (overlapping):', sum(r[0] for r in small))
for r in small[:40]: print(r[0], r[1], r[2], r[6].replace('OAI.NumberTheory.', ''), r[7].replace('OAI/NumberTheory/', ''))

#!/usr/bin/env python3
"""dom.py PLAIN_DUMP ROOT OUT.tsv [--repo CHECKOUT]
Dominator tree of the declaration reference graph from ROOT: for every declaration the source lines of everything
that the root reaches only through it.  Rows: dominated lines, dominated declarations, own lines, users (live
declarations that mention it), depth, kind, name, file:line."""
import argparse, collections, sys, time
from array import array
ap = argparse.ArgumentParser(); ap.add_argument('dump'); ap.add_argument('root'); ap.add_argument('out')
A = ap.parse_args(); T0 = time.time()
def log(*x): print(f'[{time.time()-T0:6.1f}s]', *x, file=sys.stderr, flush=True)
mods = {}; name = []; kind = []; cmod = array('I'); r0 = array('I'); r1 = array('I')
ptr = array('I', [0]); dat = array('I')
for ln in open(A.dump, encoding='utf-8'):
    t = ln[0]
    if t == 'r':
        dat.extend(int(x) for x in ln[1:].partition('|')[0].split())
    elif t == 'C':
        if name: ptr.append(len(dat))
        p = ln.rstrip('\n').split(' ', 6)
        kind.append(p[2]); cmod.append(int(p[3])); r0.append(int(p[4])); r1.append(int(p[5])); name.append(p[6])
    elif t == 'M':
        _, i, n = ln.rstrip('\n').split(' ', 2); mods[int(i)] = n
ptr.append(len(dat)); N = len(name)
ids = {n: i for i, n in enumerate(name)}; root = ids[A.root]
log(N, 'constants', len(dat), 'references')
# reverse postorder from the root
order = []; seen = bytearray(N); seen[root] = 1; st = [(root, ptr[root])]
while st:
    v, i = st[-1]
    if i < ptr[v + 1]:
        st[-1] = (v, i + 1); w = dat[i]
        if not seen[w]: seen[w] = 1; st.append((w, ptr[w]))
    else:
        order.append(v); st.pop()
order.reverse(); rpo = array('i', [-1]) * N
for k, v in enumerate(order): rpo[v] = k
M = len(order); log(M, 'reachable')
preds = [[] for _ in range(M)]
for v in order:
    a = rpo[v]
    for i in range(ptr[v], ptr[v + 1]):
        b = rpo[dat[i]]
        if b >= 0 and b != a: preds[b].append(a)
idom = array('i', [-1]) * M; idom[0] = 0
changed = True; rounds = 0
while changed:
    changed = False; rounds += 1
    for b in range(1, M):
        new = -1
        for p in preds[b]:
            if idom[p] < 0: continue
            if new < 0: new = p; continue
            x, y = p, new
            while x != y:
                while x > y: x = idom[x]
                while y > x: y = idom[y]
            new = x
        if new != idom[b]: idom[b] = new; changed = True
log('dominators after', rounds, 'rounds')
depth = array('i', [0]) * M
for b in range(1, M): depth[b] = depth[idom[b]] + 1
# source groups: overlapping ranges of one module are one declaration; its lines go to the member nearest the root
bymod = collections.defaultdict(list)
for v in order:
    if r0[v] > 0: bymod[cmod[v]].append(v)
own = array('q', [0]) * M; ndecl = array('q', [0]) * M
for m, cs in bymod.items():
    cs.sort(key=lambda i: (r0[i], -r1[i])); g = None
    def close(g):
        if g:
            best = min(g[2], key=lambda i: depth[rpo[i]]); own[rpo[best]] += g[1] - g[0] + 1; ndecl[rpo[best]] += 1
    for i in cs:
        if g and r0[i] <= g[1]: g[1] = max(g[1], r1[i]); g[2].append(i)
        else: close(g); g = [r0[i], r1[i], [i]]
    close(g)
tot = array('q', own); cnt = array('q', ndecl)
for b in range(M - 1, 0, -1):
    tot[idom[b]] += tot[b]; cnt[idom[b]] += cnt[b]
users = array('i', [0]) * M
for b in range(M): users[b] = len(set(preds[b]))
log('total lines under the root', tot[0], 'declarations', cnt[0])
rows = sorted(range(M), key=lambda b: -tot[b])
with open(A.out, 'w') as f:
    for b in rows:
        if tot[b] < 30: break
        v = order[b]; p = order[idom[b]]
        f.write(f'{tot[b]}\t{cnt[b]}\t{own[b]}\t{users[b]}\t{depth[b]}\t{kind[v]}\t{name[v]}\t'
                f'{mods.get(cmod[v], "?").replace(".", "/")}.lean:{r0[v]}\t{name[p]}\n')
with open(A.out + '.tree', 'w') as f:      # every reachable declaration with its dominator, for cone.py
    for b in range(M):
        v = order[b]; p = order[idom[b]]
        f.write(f'{name[v]}\t{name[p]}\t{mods.get(cmod[v], "?")}\t{r0[v]}\t{r1[v]}\t{kind[v]}\n')
log('done')

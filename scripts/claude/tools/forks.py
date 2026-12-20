#!/usr/bin/env python3
"""Detect forked modules: pairs of reachable modules sharing many declared lemma names.
Usage: forks.py REPO  -> writes forks.json next to tools/, prints directory-pair summary."""
import sys, os, re, collections, json
repo = sys.argv[1]
IMP = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»\']+)', re.M)
ROOT = 'OAI.NumberTheory.BSD.WeakBSD'
src = {}; todo = [ROOT]
while todo:
    m = todo.pop()
    if m in src: continue
    s = open(os.path.join(repo, m.replace('.', '/') + '.lean'), encoding='utf-8').read()
    src[m] = s; todo += [d for d in IMP.findall(s) if d.startswith('OAI.')]
HEAD = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive)\s+([^\s:({\[]+)', re.M)
names = {}; nlines = {}
for m, s in src.items():
    ns = set(x[1] for x in HEAD.findall(s))
    ns = {n for n in ns if len(n) >= 6}          # skip very short generic names
    names[m] = ns; nlines[m] = s.count('\n')
inv = collections.defaultdict(list)
for m, ns in names.items():
    for n in ns: inv[n].append(m)
pair = collections.Counter()
for n, ms in inv.items():
    if 2 <= len(ms) <= 6:                        # names declared in a handful of modules only
        ms = sorted(ms)
        for i in range(len(ms)):
            for j in range(i + 1, len(ms)): pair[(ms[i], ms[j])] += 1
res = []
for (a, b), k in pair.items():
    if k >= 6:
        j = k / min(len(names[a]), len(names[b]))
        if j >= 0.5: res.append((k, round(j, 2), a, b, nlines[a], nlines[b]))
res.sort(reverse=True)
json.dump(res, open(os.path.join(os.path.dirname(__file__), '..', 'forks.json'), 'w'))
def d(m, depth): return '.'.join(m.split('.')[2:2 + depth])
agg = collections.Counter(); cnt = collections.Counter(); smaller = collections.defaultdict(set)
for k, j, a, b, la, lb in res:
    key = tuple(sorted((d(a, 3), d(b, 3))))
    agg[key] += k; cnt[key] += 1
    smaller[key].add(a if la <= lb else b)
print('module pairs', len(res), file=sys.stderr)
for key, k in agg.most_common(60):
    print(f'{k:5d} names {cnt[key]:4d} pairs  lines(smaller side) {sum(nlines[m] for m in smaller[key]):7d}  {key[0]}  <->  {key[1]}')

#!/usr/bin/env python3
"""Rank single-importer modules by how little of their dominated subtree the rest of the tree mentions.
usage: waists.py REPO [min_lines]   -> writes waists.json, prints the best candidates."""
import sys, os, re, collections, json
repo = sys.argv[1]; minl = int(sys.argv[2]) if len(sys.argv) > 2 else 250
try: os.nice(19)
except OSError: pass
IMP = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»\']+)', re.M)
ROOT = 'OAI.NumberTheory.BSD.WeakBSD'
src = {}; deps = {}; todo = [ROOT]
while todo:
    m = todo.pop()
    if m in src: continue
    s = open(os.path.join(repo, m.replace('.', '/') + '.lean'), encoding='utf-8').read()
    src[m] = s; deps[m] = sorted(set(d for d in IMP.findall(s) if d.startswith('OAI.'))); todo += deps[m]
lines = {m: s.count('\n') for m, s in src.items()}
# dominators
order = []; seen = {ROOT}; stack = [(ROOT, iter(deps[ROOT]))]
while stack:
    m, it = stack[-1]
    for d in it:
        if d not in seen: seen.add(d); stack.append((d, iter(deps[d]))); break
    else: order.append(m); stack.pop()
rpo = order[::-1]; idx = {m: i for i, m in enumerate(rpo)}
preds = collections.defaultdict(list)
for m in rpo:
    for d in deps[m]: preds[d].append(m)
idom = {ROOT: ROOT}
def inter(a, b):
    while a != b:
        while idx[a] > idx[b]: a = idom[a]
        while idx[b] > idx[a]: b = idom[b]
    return a
ch = True
while ch:
    ch = False
    for m in rpo[1:]:
        ps = [p for p in preds[m] if p in idom]; n = ps[0]
        for p in ps[1:]: n = inter(n, p)
        if idom.get(m) != n: idom[m] = n; ch = True
kids = collections.defaultdict(list)
for m in rpo[1:]: kids[idom[m]].append(m)
def subtree(m):
    out = []; st = [m]
    while st:
        x = st.pop(); out.append(x); st += kids[x]
    return out
HEAD = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque)\s+([^\s:({\[]+)', re.M)
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*")
declared = {m: set(x[1].split('.')[-1] for x in HEAD.findall(s)) for m, s in src.items()}
hasinst = {m: bool(re.search(r'^(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*instance\b|^(?:\s*)attribute\s*\[|^\s*(?:scoped |local )?(?:notation|infix|prefix|postfix|macro|syntax|macro_rules|elab)', s, re.M)) for m, s in src.items()}
tokens = {m: set(WORD.findall(re.sub(r'^\s*(?:public\s+)?import .*$', '', s, flags=re.M))) for m, s in src.items()}
where = collections.defaultdict(set)
for m, ts in tokens.items():
    for t in ts: where[t].add(m)
res = []
for b in rpo[1:]:
    if len(preds[b]) != 1: continue
    sub = subtree(b); L = sum(lines[x] for x in sub)
    if L < minl: continue
    S = set(sub); used = []
    for x in sub:
        for n in declared[x]:
            if any(w not in S for w in where.get(n, ())): used.append(n)
    ndecl = sum(len(declared[x]) for x in sub)
    res.append({'mod': b, 'importer': preds[b][0], 'modules': len(sub), 'lines': L, 'declared': ndecl, 'width': len(set(used)),
                'used': sorted(set(used))[:12], 'attrs': sum(1 for x in sub if hasinst[x])})
res.sort(key=lambda r: (-r['lines'] / (r['width'] + 0.5)))
json.dump(res, open(os.path.join(os.path.dirname(__file__), '..', 'waists.json'), 'w'))
print('single-importer subtrees >=', minl, 'lines:', len(res), file=sys.stderr)
for r in res[:70]:
    print(f"{r['lines']:7d}L {r['modules']:4d}m width {r['width']:3d}/{r['declared']:<4d} inst/attr mods {r['attrs']:3d}  {r['mod'].split('NumberTheory.')[-1]}  <- {r['importer'].split('NumberTheory.')[-1]}  {' '.join(r['used'][:5])}")

#!/usr/bin/env python3
"""Static scan for structure/class fields that are never mentioned by name outside their declaration and
providers (`f := ...`).  Positional uses (anonymous-constructor patterns) are NOT detected, so every hit is a
candidate to verify by reading the consumers.  Usage: fields.py REPO  -> writes fields.json"""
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
SH = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable)\s+)*(structure|class)\s+([^\s:({\[]+)(.*)$')
FH = re.compile(r'^  (?:protected\s+|private\s+)?([A-Za-z_][A-Za-z0-9_\'!?₀-₉]*)\s*(?=[:({\[⦃]|$)')
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?₀-₉]*")
structs = []   # (module, name, line, [(field, line, nlines)])
for m, s in src.items():
    lines = s.split('\n'); i = 0
    while i < len(lines):
        mm = SH.match(lines[i])
        if not mm: i += 1; continue
        name = mm.group(2); j = i
        # find the line carrying `where`
        while j < len(lines) and not re.search(r'\bwhere\s*$', lines[j]) and j - i < 12:
            j += 1
            if j < len(lines) and lines[j] and not lines[j][0].isspace(): break
        if j >= len(lines) or not re.search(r'\bwhere\s*$', lines[j]): i += 1; continue
        k = j + 1; fields = []
        while k < len(lines) and (not lines[k] or lines[k][0].isspace()):
            fm = FH.match(lines[k])
            if fm and not lines[k].lstrip().startswith(('--', '/-')) and fm.group(1) not in ('mk', 'deriving'):
                fields.append([fm.group(1), k + 1, 1])
            elif fields: fields[-1][2] += 1
            k += 1
        if fields: structs.append((m, name, i + 1, fields))
        i = k
# global word counts, and counts of provider-style lines
total = collections.Counter(); prov = collections.Counter(); decl = collections.Counter()
PROV = re.compile(r"^\s*(?:·\s*)?([A-Za-z_][A-Za-z0-9_'!?₀-₉]*)(?:\s+[^:=]*)?\s*:=")
for m, s in src.items():
    for ln in s.split('\n'):
        st = ln.lstrip()
        if st.startswith('--'): continue
        ws = WORD.findall(ln)
        total.update(ws)
        pm = PROV.match(ln)
        if pm and ln[:1].isspace(): prov[pm.group(1)] += 1
for m, name, ln, fields in structs:
    for f, _, _ in fields: decl[f] += 1
out = []
nf = 0
for m, name, ln, fields in structs:
    dead = []
    for f, fl, n in fields:
        nf += 1
        if total[f] - decl[f] - prov[f] <= 0: dead.append((f, fl, n))
    if dead: out.append({'module': m, 'struct': name, 'line': ln, 'nfields': len(fields), 'dead': dead})
json.dump(out, open(os.path.join(os.path.dirname(__file__), '..', 'fields.json'), 'w'))
print('structures', len(structs), 'fields', nf, 'structures with name-unused fields', len(out), 'such fields', sum(len(o['dead']) for o in out), file=sys.stderr)
agg = collections.Counter()
for o in out: agg['.'.join(o['module'].split('.')[2:5])] += len(o['dead'])
for k, v in agg.most_common(40): print(v, k)

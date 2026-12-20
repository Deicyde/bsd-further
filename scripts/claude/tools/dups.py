#!/usr/bin/env python3
"""Find declarations whose statement text is identical (after whitespace normalisation and removal of the
declared name) in two or more places of the reachable tree.  Usage: dups.py REPO [min_statement_chars]"""
import sys, os, re, collections, json
repo = sys.argv[1]; minlen = int(sys.argv[2]) if len(sys.argv) > 2 else 60
sys.path.insert(0, os.path.dirname(__file__))
IMP = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»\']+)', re.M)
ROOT = 'OAI.NumberTheory.BSD.WeakBSD'
seen = {}; todo = [ROOT]
while todo:
    m = todo.pop()
    if m in seen: continue
    src = open(os.path.join(repo, m.replace('.', '/') + '.lean'), encoding='utf-8').read()
    seen[m] = src
    todo += [d for d in IMP.findall(src) if d.startswith('OAI.')]
HEAD = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|nonrec|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:({\[]+)?', re.M)
groups = collections.defaultdict(list)
ndecl = 0; kinds = collections.Counter()
for m, src in seen.items():
    lines = src.split('\n')
    starts = []
    for i, ln in enumerate(lines):
        if ln[:1].isspace() or not ln: continue
        mm = HEAD.match(ln)
        if mm: starts.append((i, mm.group(1), mm.group(2) or ''))
    # declaration extends to next column-0 command start (approx)
    col0 = [i for i, ln in enumerate(lines) if ln and not ln[0].isspace() and not ln.startswith(('--', '/-', '-/', '|', ')', ']', '}'))]
    nxt = {}
    for a, b in zip(col0, col0[1:] + [len(lines)]): nxt[a] = b
    for i, kind, name in starts:
        ndecl += 1; kinds[kind] += 1
        end = nxt.get(i, len(lines))
        body = '\n'.join(lines[i:end])
        if kind not in ('theorem', 'lemma'): continue
        # statement = up to first ':=' at paren depth 0 (approx: first ' := ' or ':=\n')
        k = body.find(':=')
        if k < 0: continue
        stmt = body[:k]
        stmt = HEAD.sub(lambda q: q.group(1), stmt, count=1)   # drop name and modifiers
        stmt = re.sub(r'\s+', ' ', stmt).strip()
        if len(stmt) < minlen: continue
        groups[stmt].append((m, name, i + 1, end - i))
print('modules', len(seen), 'declarations', ndecl, dict(kinds), file=sys.stderr)
dup = {s: v for s, v in groups.items() if len(v) > 1}
tot = sum(sum(n for _, _, _, n in v[1:]) for v in dup.values())
cross = {s: v for s, v in dup.items() if len({x[0] for x in v}) > 1}
print('duplicate statement groups', len(dup), 'cross-module', len(cross), 'redundant lines (all but first copy)', tot, file=sys.stderr)
out = sorted(dup.items(), key=lambda kv: -sum(n for _, _, _, n in kv[1][1:]))
json.dump([{'stmt': s, 'copies': v} for s, v in out], open(os.path.join(os.path.dirname(__file__), '..', 'dups.json'), 'w'))
for s, v in out[:25]:
    print(sum(n for _, _, _, n in v[1:]), len(v), s[:150].replace('\n', ' '))
    for m, name, ln, n in v[:4]: print('     ', m.split('NumberTheory.')[-1], name, f'L{ln}', n)

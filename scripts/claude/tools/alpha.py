#!/usr/bin/env python3
"""Renaming-robust duplicate detector.
alpha.py REPO [MIN_TOKENS]  -> writes alpha.json next to tools/ and prints a summary.

Every declaration is tokenized and alpha-normalized: its own name is dropped, and each identifier is replaced by
the index of its first occurrence inside the declaration (keywords and tactic names are kept). Two declarations
with the same normalized token stream are the same text up to a consistent renaming of every name they mention.
"""
import sys, os, re, json, hashlib, collections
repo = sys.argv[1]
MINTOK = int(sys.argv[2]) if len(sys.argv) > 2 else 60
ROOT = 'OAI.NumberTheory.BSD.WeakBSD'
IMP = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»\']+)', re.M)
src = {}; todo = [ROOT]
while todo:
    m = todo.pop()
    if m in src: continue
    try: s = open(os.path.join(repo, m.replace('.', '/') + '.lean'), encoding='utf-8').read()
    except FileNotFoundError: continue
    src[m] = s; todo += [d for d in IMP.findall(s) if d.startswith('OAI.')]
KW = set('''by fun have show from exact intro intros rintro obtain rcases cases induction with at using simp simpa
rw rewrite rwa apply refine constructor calc match if then else let in do where theorem lemma def abbrev instance
structure class inductive private protected noncomputable nonrec public omega linarith nlinarith positivity ring
ring_nf norm_num field_simp gcongr fun_prop aesop grind decide exact_mod_cast push_cast norm_cast ext funext congr
specialize unfold change conv set classical by_contra by_cases contrapose push_neg use exists left right trivial
rfl subst simp_all simp_rw only infer_instance tauto absurd exfalso generalize revert clear rename_i all_goals
any_goals first try repeat next case fin_cases interval_cases nth_rewrite nth_rw erw dsimp delta filter_upwards
bound continuity measurability exact? apply? Type Prop Sort forall exists extends deriving open variable'''.split())
TOK = re.compile(r"[A-Za-z_\u00C0-\u024F\u0370-\u03FF\u1D00-\u1DBF\u2070-\u209F\u2100-\u214F][A-Za-z0-9_'\u00C0-\u024F\u0370-\u03FF\u1D00-\u1DBF\u2070-\u209F\u2100-\u214F!?.]*|\d+|--.*|\S")
HEAD = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|nonrec|unsafe|partial)\s+)*'
                  r'(theorem|lemma|def|abbrev|instance|structure|class|inductive)\b\s*([^\s:({\[⦃]*)')
STOP = re.compile(r'^(end|namespace|section|open|variable|universe|attribute|export|set_option|@\[|/-|--|macro|syntax|elab|'
                  r'initialize|notation|infix|prefix|postfix|local|scoped|omit|include|suppress_compilation|mutual|#)')
def decls(s):
    out = []; cur = None
    for i, line in enumerate(s.split('\n')):
        h = HEAD.match(line)
        if h:
            if cur: out.append(cur)
            cur = [h.group(1), h.group(2), i, [line]]
        elif cur is not None:
            if line[:1] not in (' ', '\t', '') and STOP.match(line):
                out.append(cur); cur = None
            else:
                cur[3].append(line)
    if cur: out.append(cur)
    return out
def norm(kind, name, lines):
    text = '\n'.join(lines)
    text = re.sub(r'/-.*?-/', ' ', text, flags=re.S)
    toks = [t for t in TOK.findall(text) if not t.startswith('--')]
    ids = {}; out = []
    skipped = False
    for t in toks:
        if t[0].isalpha() or t[0] == '_' or ord(t[0]) > 127 and t[0].isalpha():
            if not skipped and t == name:
                skipped = True; continue
            if t in KW: out.append(t); continue
            parts = t.split('.')
            # keep the projection-style structure: each dotted component is renamed separately
            out.append('.'.join('v%d' % ids.setdefault(p, len(ids)) if p not in KW and not p.isdigit() else p for p in parts))
        else:
            out.append(t)
    return out
groups = collections.defaultdict(list)
ndecl = 0; ntok = 0
for m, s in src.items():
    for kind, name, line, body in decls(s):
        t = norm(kind, name, body)
        ndecl += 1
        if len(t) < MINTOK: continue
        ntok += len(t)
        h = hashlib.sha1(' '.join(t).encode()).hexdigest()[:16]
        groups[h].append((m, name, line + 1, len(body), len(t), kind))
dup = {h: g for h, g in groups.items() if len(g) > 1}
extra_lines = sum(sum(x[3] for x in g) - max(x[3] for x in g) for g in dup.values())
print(f'modules {len(src)}  declarations {ndecl}  with >= {MINTOK} tokens {sum(len(g) for g in groups.values())}')
print(f'duplicate groups {len(dup)}  declarations in them {sum(len(g) for g in dup.values())}  removable lines if each group kept one copy: {extra_lines}')
pair = collections.Counter(); pairn = collections.Counter()
for g in dup.values():
    ms = sorted({x[0] for x in g})
    w = min(x[3] for x in g)
    for i in range(len(ms)):
        for j in range(i + 1, len(ms)):
            pair[(ms[i], ms[j])] += w; pairn[(ms[i], ms[j])] += 1
sh = lambda m: '.'.join(m.split('.')[2:])
nl = {m: s.count('\n') for m, s in src.items()}
print('\ntop module pairs by shared duplicate lines:')
for (a, b), w in pair.most_common(60):
    print(f'{w:5d} lines {pairn[(a, b)]:3d} decls  {sh(a)} ({nl[a]})  |  {sh(b)} ({nl[b]})')
d3 = lambda m: '.'.join(m.split('.')[2:5])
agg = collections.Counter()
for (a, b), w in pair.items(): agg[tuple(sorted((d3(a), d3(b))))] += w
print('\ntop area pairs:')
for k, w in agg.most_common(40): print(f'{w:6d}  {k[0]}  |  {k[1]}')
same = sum(sum(x[3] for x in g) - max(x[3] for x in g) for g in dup.values() if len({x[0] for x in g}) == 1)
print(f'\nduplicates inside a single module: {same} lines')
json.dump({'groups': [g for g in dup.values()], 'pairs': [[a, b, w, pairn[(a, b)]] for (a, b), w in pair.most_common(5000)]},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'alpha.json'), 'w'))

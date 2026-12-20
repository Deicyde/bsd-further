#!/usr/bin/env python3
"""Declarations that are the same up to a consistent renaming of project constants.

usage: bisim.py SHAPES RANGES OUT.tsv

SHAPES: output of the `shapes` program (H rows: statement shapes, V rows: definition bodies).
RANGES: fineA.ranges.tsv (module, first, last, live, kind, name, ...).
Coarsest partition in which two constants are together only if kind, statement shape and (for definitions)
body shape agree and the constants they mention are together position by position; an inductive type also
carries its constructors.  Theorems need equal statements only.
"""
import sys, collections

def main():
    shapes, ranges, out = sys.argv[1:4]
    kind = {}; tsh = {}; tc = {}; vsh = {}; vc = {}
    for l in open(shapes, encoding='utf-8'):
        p = l.rstrip('\n').split(' ')
        if p[0] == 'H':
            kind[p[1]] = p[2]; tsh[p[1]] = p[3]; tc[p[1]] = p[5:]
        elif p[0] == 'V':
            vsh[p[1]] = p[2]; vc[p[1]] = p[3:]
    names = list(kind)
    ctors = collections.defaultdict(list)
    for n in names:
        if kind[n] == 'ctor':
            ctors[n.rsplit('.', 1)[0]].append(n)
    lines = {}; mod = {}
    for l in open(ranges, encoding='utf-8'):
        p = l.rstrip('\n').split('\t')
        try: lines[p[5]] = int(p[2]) - int(p[1]) + 1; mod[p[5]] = p[0]
        except Exception: pass
    cls = {}
    for n in names:
        t = tsh[n]; v = vsh.get(n, '') if kind[n] != 'thm' else ''
        if t == '0' or v == '0': cls[n] = ('own', n)          # too large to compare
        else: cls[n] = (kind[n], t, v, len(ctors.get(n, ())))
    def ref(d, cur):
        c = cur.get(d)
        if c is not None: return c
        # a generated constant without a row (recursor, matcher): the class of its owner plus its own suffix
        q = d
        while '.' in q:
            q, _, _ = q.rpartition('.')
            if q in cur: return ('m', cur[q], d[len(q):])
        return ('x', d)
    nclass = len(set(cls.values())); rounds = 0
    ids = {}
    while True:
        rounds += 1
        new = {}
        for n in names:
            c = cls[n]
            if c[0] == 'own': new[n] = c; continue
            sig = (c, tuple(ref(d, cls) for d in tc[n]),
                   tuple(ref(d, cls) for d in vc.get(n, ())) if kind[n] != 'thm' else (),
                   tuple(cls[x] for x in ctors.get(n, ())))
            new[n] = sig
        # compress signatures to integers
        ids = {}
        for n in names:
            s = new[n]
            if s not in ids: ids[s] = len(ids)
        comp = {n: (ids[new[n]] if new[n][0] != 'own' else ('own', n)) for n in names}
        k = len(set(comp.values()))
        # carry the kind forward through compressed ids
        cls = {n: (comp[n] if isinstance(comp[n], tuple) else ('c', comp[n])) for n in names}
        print(f'round {rounds}: {k} classes', file=sys.stderr)
        if k == nclass: break
        nclass = k
        if rounds > 200: break
    groups = collections.defaultdict(list)
    for n in names:
        if cls[n][0] == 'c': groups[cls[n][1]].append(n)
    res = []
    for g in groups.values():
        src = [n for n in g if lines.get(n, 0) > 0]
        if len(src) < 2: continue
        # the same declaration seen twice (private name and public alias) does not count
        if len({(mod.get(n), lines.get(n)) for n in src}) < 2 and len({mod.get(n) for n in src}) < 2: continue
        ls = sorted((lines[n] for n in src), reverse=True)
        res.append((sum(ls) - ls[0], len(src), kind[src[0]], src))
    res.sort(key=lambda r: -r[0])
    tot = sum(r[0] for r in res)
    bykind = collections.Counter(); 
    for r in res: bykind[r[2]] += r[0]
    with open(out, 'w', encoding='utf-8') as f:
        f.write('removable_lines\tmembers\tkind\tnames(module:lines)\n')
        for r in res:
            f.write(f'{r[0]}\t{r[1]}\t{r[2]}\t' + ' '.join(f'{n}({mod.get(n,"?")}:{lines.get(n,0)})' for n in r[3]) + '\n')
    print(f'{len(res)} groups with at least two source declarations; removable lines {tot}; by kind {dict(bykind)}')

main()

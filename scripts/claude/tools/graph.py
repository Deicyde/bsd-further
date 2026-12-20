#!/usr/bin/env python3
"""Import-graph tool for bsd-further.  Usage: graph.py REPO CMD [ARGS]
  top [N]            largest dominators: modules whose removal frees the most lines
  dom MOD            what becomes unreachable if MOD is removed (modules, lines), with a sample
  rdeps MOD          direct importers of MOD
  deps MOD           direct OAI imports of MOD
  cone MOD           transitive OAI imports of MOD (count, lines)
  cut MOD [MOD..]    what becomes unreachable if all listed modules are removed together
  edge A B           what becomes unreachable if the import A -> B is dropped
  tree PREFIX        per-subdirectory reachable modules/lines under PREFIX (path prefix)
  iface PREFIX       modules under PREFIX imported from outside PREFIX, with their outside importers
  check              confirm every import resolves and print totals (use this instead of running lean)
Module names are dotted (OAI.NumberTheory...) or file paths.
"""
import sys, os, re, collections
sys.setrecursionlimit(1000000)
ROOT = 'OAI.NumberTheory.BSD.WeakBSD'
IMP = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»\']+)', re.M)

def norm(m):
    m = m.strip()
    if m.endswith('.lean'): m = m[:-5]
    return m.replace('/', '.')

def _throttle():
    import fcntl, ctypes
    try: os.nice(19)
    except OSError: pass
    try: ctypes.CDLL(None, use_errno=True).syscall(251, 1, 0, 3 << 13)   # ioprio_set: idle class
    except Exception: pass
    lock = open('/home/cinna/.cache/agent-work/bsd-claude/tools/.graph.lock', 'w')
    fcntl.flock(lock, fcntl.LOCK_EX)                                      # one scan at a time, machine-wide
    return lock

def load(repo):
    import pickle, hashlib
    repo = os.path.realpath(repo)
    cdir = '/home/cinna/.cache/agent-work/bsd-claude/cache'
    os.makedirs(cdir, exist_ok=True)
    cpath = os.path.join(cdir, hashlib.sha1(repo.encode()).hexdigest() + '.pkl')
    try: cache = pickle.load(open(cpath, 'rb'))
    except Exception: cache = {}
    deps, lines, new = {}, {}, {}
    todo = [ROOT]; dirty = False
    while todo:
        m = todo.pop()
        if m in deps: continue
        p = os.path.join(repo, m.replace('.', '/') + '.lean')
        st = os.stat(p)
        c = cache.get(m)
        if c and c[0] == st.st_mtime_ns and c[1] == st.st_size:
            deps[m], lines[m] = c[2], c[3]
        else:
            src = open(p, encoding='utf-8').read()
            lines[m] = src.count('\n') + (0 if src.endswith('\n') or not src else 1)
            deps[m] = sorted(set(d for d in IMP.findall(src) if d.startswith('OAI.')))
            dirty = True
        new[m] = (st.st_mtime_ns, st.st_size, deps[m], lines[m])
        todo.extend(deps[m])
    if dirty or len(new) != len(cache):
        tmp = cpath + '.%d' % os.getpid()
        pickle.dump(new, open(tmp, 'wb')); os.replace(tmp, cpath)
    return deps, lines

def reach(deps, removed=frozenset(), dropped=frozenset()):
    seen = set(); todo = [ROOT]
    while todo:
        m = todo.pop()
        if m in seen or m in removed: continue
        seen.add(m)
        for d in deps[m]:
            if (m, d) not in dropped: todo.append(d)
    return seen

def idoms(deps):
    # reverse postorder from root, Cooper-Harvey-Kennedy
    order = []; seen = set()
    stack = [(ROOT, iter(deps[ROOT]))]; seen.add(ROOT)
    while stack:
        m, it = stack[-1]
        for d in it:
            if d not in seen:
                seen.add(d); stack.append((d, iter(deps[d]))); break
        else:
            order.append(m); stack.pop()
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
    changed = True
    while changed:
        changed = False
        for m in rpo[1:]:
            ps = [p for p in preds[m] if p in idom]
            new = ps[0]
            for p in ps[1:]: new = inter(new, p)
            if idom.get(m) != new: idom[m] = new; changed = True
    return idom, rpo, preds

def main():
    repo, cmd, args = sys.argv[1], sys.argv[2], sys.argv[3:]
    _lock = _throttle()
    deps, lines = load(repo)
    tot = sum(lines.values())
    def show(dead, n=25):
        dl = sum(lines[m] for m in dead)
        print(f'{len(dead)} modules, {dl} lines ({100*dl/tot:.2f}% of {tot})')
        agg = collections.Counter()
        for m in dead: agg['.'.join(m.split('.')[:5])] += lines[m]
        for k, v in agg.most_common(n): print(f'  {v:8d} {k}')
    if cmd == 'top':
        idom, rpo, preds = idoms(deps)
        sub = {m: lines[m] for m in rpo}; cnt = {m: 1 for m in rpo}
        for m in reversed(rpo):
            if m != ROOT: sub[idom[m]] += sub[m]; cnt[idom[m]] += cnt[m]
        n = int(args[0]) if args else 60
        for m in sorted(rpo, key=lambda m: -sub[m])[:n]:
            print(f'{sub[m]:8d} {cnt[m]:6d} {lines[m]:6d} {len(preds[m]):3d}  {m}   <- {idom[m].split("NumberTheory.")[-1]}')
        print('columns: dominated lines, dominated modules, own lines, direct importers, module, immediate dominator')
    elif cmd in ('dom', 'cut'):
        rm = frozenset(norm(a) for a in args)
        dead = set(deps) - reach(deps, removed=rm)
        show(dead)
    elif cmd == 'edge':
        a, b = norm(args[0]), norm(args[1])
        dead = set(deps) - reach(deps, dropped=frozenset([(a, b)]))
        show(dead)
    elif cmd == 'rdeps':
        t = norm(args[0])
        for m in sorted(deps):
            if t in deps[m]: print(m)
    elif cmd == 'deps':
        for d in deps[norm(args[0])]: print(d, lines[d])
    elif cmd == 'cone':
        t = norm(args[0]); seen = set(); todo = [t]
        while todo:
            m = todo.pop()
            if m in seen: continue
            seen.add(m); todo.extend(deps[m])
        print(len(seen), 'modules', sum(lines[m] for m in seen), 'lines')
    elif cmd == 'tree':
        pre = norm(args[0]); k = len(pre.split('.')) + 1
        agg = collections.Counter(); cnt = collections.Counter()
        for m in deps:
            if m.startswith(pre):
                key = '.'.join(m.split('.')[:k]); agg[key] += lines[m]; cnt[key] += 1
        for key, v in agg.most_common(): print(f'{v:8d} {cnt[key]:5d} {key}')
    elif cmd == 'iface':
        pre = norm(args[0])
        for m in sorted(deps):
            if m.startswith(pre):
                outs = [x for x in deps if not x.startswith(pre) and m in deps[x]]
                if outs: print(m, lines[m], '<-', ' '.join(o.split('NumberTheory.')[-1] for o in outs[:8]), ('(+%d)' % (len(outs)-8) if len(outs) > 8 else ''))
    elif cmd == 'check':
        print(f'OK: every import resolves; {len(deps)} modules, {tot} lines reachable')
    else:
        print(__doc__)
main()

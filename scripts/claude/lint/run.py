#!/usr/bin/env python3
"""Run a linter plugin over a sample of modules and collect its findings.

usage: run.py PLUGIN.so STEP SHARDS SHARD OUTDIR [dead|opens]

Modules are the .lean files under OAI in sorted order; every STEP-th is taken, and of those the ones whose
position is SHARD modulo SHARDS.  Each is compiled on its own against the objects in LEAN_PATH.
Writes OUTDIR/dead-SHARD.tsv (file, first line, first column, last line, last column, kind, names, later
mentions) and OUTDIR/modules-SHARD.tsv (file, lines, seconds, exit code, dead steps, errors).
With `opens` the findings are the OPENUSE lines of the open-namespace linter, written to OUTDIR/opens-SHARD.tsv
(file, line, column, line of the command, index, count, form, namespace, used, dup, syn, inst, kinds, why).
"""
import concurrent.futures, os, re, subprocess, sys, time

RADCOM = 'OAI/NumberTheory/BSD/RADCOM'
OPENS = re.compile(r'^(.*?):\d+:\d+: warning: OPENUSE (\d+):(\d+) cmd=(\d+) idx=(\d+)/(\d+) form=(\S+) ns=(\S*) '
                   r'used=(\d) dup=(\d) syn=(\d) inst=(\d) kinds=\[(.*?)\] why=(.*)$')
KIND = 'dead'
DEAD = re.compile(r'^(.*?):\d+:\d+: warning: DEADSTEP (\d+):(\d+)-(\d+):(\d+) kind=(\S+) names=\[(.*?)\] refs=\[(.*?)\]')


def one(plugin, path):
    opts = ['-DautoImplicit=false'] + (['-DElab.async=false'] if KIND == 'opens' else [])
    if path.startswith(RADCOM + '/') or path == RADCOM + '.lean':
        opts += ['-Dbackward.isDefEq.respectTransparency=false',
                 '-Dbackward.inferInstanceAs.wrap.reuseSubInstances=false']
    t = time.time()
    try:
        r = subprocess.run(['lean', f'--plugin={plugin}', *opts, path], capture_output=True, text=True, timeout=2400)
        out, rc = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        out, rc = (e.stdout or b'').decode('utf-8', 'replace') if isinstance(e.stdout, bytes) else (e.stdout or ''), 124
    dead = [m.groups() for m in map((OPENS if KIND == 'opens' else DEAD).match, out.split('\n')) if m]
    errs = [l for l in out.split('\n') if ': error' in l]
    return path, sum(1 for _ in open(path, encoding='utf-8')), round(time.time() - t), rc, dead, errs


def main():
    global KIND
    KIND = sys.argv[6] if len(sys.argv) > 6 else 'dead'
    plugin, step, shards, shard, outdir = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    mods = sorted(os.path.join(r, f) for r, _, fs in os.walk('OAI') for f in fs if f.endswith('.lean'))
    pick = [m for i, m in enumerate(mods) if i % step == 0]
    pick = [m for j, m in enumerate(pick) if j % shards == shard]
    os.makedirs(outdir, exist_ok=True)
    print(f'{len(mods)} modules, {len(pick)} in this shard', flush=True)
    nd = ne = 0
    with open(f'{outdir}/{KIND}-{shard}.tsv', 'w') as fd, open(f'{outdir}/modules-{shard}.tsv', 'w') as fm, \
            concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 4) as ex:
        for path, n, secs, rc, dead, errs in ex.map(lambda p: one(plugin, p), pick):
            fm.write(f'{path}\t{n}\t{secs}\t{rc}\t{len(dead)}\t{len(errs)}\n'); fm.flush()
            for d in dead:
                fd.write(path + '\t' + '\t'.join(d[1:]) + '\n')
            fd.flush()
            nd += len(dead); ne += 1 if rc else 0
            if rc: print(f'rc={rc} {path}: ' + (errs[0][:300] if errs else ''), flush=True)
    print(f'findings {nd}, modules with a nonzero exit {ne}', flush=True)


main()

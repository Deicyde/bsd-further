#!/usr/bin/env python3
"""fails.py RUN_ID [--errors N]: download the manifests of a wave build run and list failed modules with their errors."""
import glob, json, os, subprocess, sys, tempfile, argparse
ap = argparse.ArgumentParser(); ap.add_argument('run'); ap.add_argument('--errors', type=int, default=3)
ap.add_argument('--width', type=int, default=230)
a = ap.parse_args()
base = os.environ.get('TMPDIR', '/tmp')
d = tempfile.mkdtemp(prefix=f'fails-{a.run}-', dir=base)
subprocess.run(['gh', 'run', 'download', a.run, '-R', '1337isnot1337/bsd-further', '-p', 'man-*', '-D', d],
               capture_output=True)
tot = 0; fails = {}; kept = {}     # kept: module with errors whose object was written (keep-going) -> behind another
for f in sorted(glob.glob(d + '/man-*/man-*.json')):
    m = json.load(open(f)); tot += len(m.get('compiled', []))
    for mod, info in m.get('failed', {}).items(): fails[mod] = (os.path.dirname(f), info)
    for mod, info in m.get('kept', {}).items():
        fails[mod] = (os.path.dirname(f), info); kept[mod] = bool(info.get('behind'))
first = [x for x in fails if not kept.get(x)]
print(f'compiled {tot}, failed {len(fails)}' + (f', of which {len(first)} import no module with errors' if kept else '') + f'  ({d})')
for mod, (dd, info) in sorted(fails.items(), key=lambda kv: (kept.get(kv[0], False), kv[0])):
    lp = os.path.join(dd, 'logs', mod + '.log')
    txt = open(lp, errors='replace').read() if os.path.exists(lp) else str(info)
    ls = txt.split('\n'); shown = 0
    print('==', mod, '(imports a module with errors: may be a consequence)' if kept.get(mod) else '')
    for i, l in enumerate(ls):
        if ': error' in l:
            print('   ', l[:a.width])
            for x in ls[i + 1:i + 3]:
                if x.strip() and ': error' not in x: print('       ', x[:a.width])
            shown += 1
            if shown >= a.errors: break

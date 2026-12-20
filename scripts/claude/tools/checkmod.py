#!/usr/bin/env python3
"""check LANE MODULE...  compile modules from wt/LANE into ov/LANE against the shared base build and report."""
import json, os, subprocess, sys
B = '/home/cinna/.cache/agent-work/bsd-claude'
lane, mods = sys.argv[1], sys.argv[2:]
src, ov, base = f'{B}/wt/{lane}', f'{B}/ov/{lane}', f'{B}/out'
if not os.path.isdir(src) or not mods:
    sys.exit('usage: check LANE MODULE...   (LANE is a worktree under wt/, MODULE a dotted module name)')
mods = [m[:-5].replace('/', '.') if m.endswith('.lean') else m for m in mods]
os.makedirs(ov, exist_ok=True)
cmd = ['python3', f'{B}/tools/build.py', src, ov, '--base', base, '--jobs', '1', '--threads', '2', '--min-mem', '3']
dry = subprocess.run(cmd + ['--dry'] + mods, capture_output=True, text=True)
if dry.returncode and 'MISSING IMPORT' in dry.stdout + dry.stderr or 'no source' in dry.stdout + dry.stderr:
    print((dry.stdout + dry.stderr).strip()); sys.exit(2)
stale = [l.split()[1] for l in dry.stdout.splitlines() if l.startswith('stale ')]
if len(stale) > 25:
    print(f'{len(stale)} modules in the import cone are not built in the shared base yet, so this check would be slow.')
    print('Not built (first 10):', ' '.join(stale[:10]))
    print('Work on a module whose imports are already built, or ask the coordinator to prioritise this cone.')
    sys.exit(3)
# a module the shared build has not reached yet gets its untouched version compiled once, as the baseline
pre = f'{B}/out-pre'
need = [m for m in mods if not os.path.exists(f'{base}/{m.replace(".", "/")}.stamp')
        and not os.path.exists(f'{pre}/{m.replace(".", "/")}.stamp')]
if need:
    os.makedirs(pre, exist_ok=True)
    subprocess.run(['python3', f'{B}/tools/build.py', f'{B}/wt/base0', pre, '--base', base, '--jobs', '1',
                    '--threads', '2', '--min-mem', '3'] + need, capture_output=True, text=True)
run = subprocess.run(cmd + mods, capture_output=True, text=True)
rel = lambda m: m.replace('.', '/')
def stamp(root, m):
    try: return json.load(open(f'{root}/{rel(m)}.stamp'))
    except Exception: return None
bad = 0
for m in stale if stale else mods:
    lp = f'{ov}/logs/{m}.log'
    o, b = stamp(ov, m), stamp(base, m) or stamp(pre, m)
    if o is None and os.path.exists(lp) and m in run.stdout:
        bad += 1
        print(f'FAILED  {m}')
        print(''.join(open(lp, errors='replace').readlines()[:60]).rstrip())
        continue
    if o is None:
        print(f'reused  {m}  (identical to the base build)' if b else f'blocked {m}  (an import failed)')
        bad += 0 if b else 1
        continue
    iface = 'no baseline yet' if b is None else ('interface unchanged' if b['x'] == o['x'] else
            'INTERFACE CHANGED (importers must be rebuilt; fine only if you meant to change a public statement or axiom use)')
    warn = ''
    if os.path.exists(lp):
        w = [l for l in open(lp, errors='replace') if 'warning' in l]
        warn = f'  {len(w)} warning lines in {lp}' if w else ''
    print(f'ok      {m}  {o["secs"]}s  {iface}{warn}')
print(run.stdout.strip().splitlines()[-1] if run.stdout.strip() else run.stderr.strip()[-400:])
sys.exit(1 if bad or run.returncode else 0)

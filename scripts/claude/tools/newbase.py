#!/usr/bin/env python3
"""newbase.py RUN [--keep]

Make a finished full build the base of later runs.  Downloads the `out` artifact of RUN (every object in one
file), reads the stamp record stored next to each object, and writes

  tools/bases/RUN.json.zst   the records; citry puts them in the tree so the plan step needs no API call
  tools/bases/RUN.txt        RUN:ARTIFACT, the form the build files fetch in one call (citry --base)
  tools/base-run.txt         the same line, with --default

The download goes to a fresh folder in $TMPDIR and is removed afterwards unless --keep is given.
"""
import argparse, json, os, subprocess, sys, tempfile

REPO = '1337isnot1337/bsd-further'
B = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('run')
    ap.add_argument('--keep', action='store_true')
    ap.add_argument('--default', action='store_true', help='also make it the default base of citry')
    a = ap.parse_args()
    arts = json.loads(subprocess.check_output(
        ['gh', 'api', f'repos/{REPO}/actions/runs/{a.run}/artifacts?per_page=100&name=out']))['artifacts']
    arts = [x for x in arts if not x['expired']]
    if not arts:
        sys.exit(f'run {a.run} has no out artifact (the build was not complete)')
    aid = arts[0]['id']
    d = tempfile.mkdtemp(prefix=f'newbase-{a.run}-')
    z = os.path.join(d, 'a.zip')
    with open(z, 'wb') as f:
        subprocess.check_call(['gh', 'api', f'repos/{REPO}/actions/artifacts/{aid}/zip'], stdout=f)
    subprocess.check_call(['unzip', '-q', '-o', z, '-d', d])
    os.remove(z)
    st = os.path.join(d, 'stamps')
    os.makedirs(st)
    subprocess.check_call(['tar', '--zstd', '-xf', os.path.join(d, 'out.tar.zst'), '-C', st,
                           '--strip-components=1', '--wildcards', '*.stamp'])
    rec = {}
    for root, _, files in os.walk(st):
        for f in files:
            if f.endswith('.stamp'):
                p = os.path.join(root, f)
                m = os.path.relpath(p, st)[:-len('.stamp')].replace(os.sep, '.')
                with open(p) as fh:
                    rec[m] = json.load(fh)
    if len(rec) < 1000:
        sys.exit(f'only {len(rec)} records found in {d}; nothing written')
    os.makedirs(os.path.join(B, 'tools', 'bases'), exist_ok=True)
    out = os.path.join(B, 'tools', 'bases', f'{a.run}.json')
    with open(out, 'w') as f:
        json.dump({'records': rec, 'failed': {}, 'compiled': sorted(rec)}, f, separators=(',', ':'))
    subprocess.check_call(['zstd', '-q', '-19', '-f', '--rm', out])
    with open(os.path.join(B, 'tools', 'bases', f'{a.run}.txt'), 'w') as f:
        f.write(f'{a.run}:{aid}\n')
    print(f'{len(rec)} records; use it with: citry LANE --base {B}/tools/bases/{a.run}.txt')
    if a.default:
        with open(os.path.join(B, 'tools', 'base-run.txt'), 'w') as f:
            f.write(f'{a.run}:{aid}\n')
        print('it is now the default base')
    if a.keep:
        print('kept', d)
    else:
        import shutil
        shutil.rmtree(d)

if __name__ == '__main__':
    main()

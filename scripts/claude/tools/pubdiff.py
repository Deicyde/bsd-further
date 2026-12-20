#!/usr/bin/env python3
"""pubdiff.py RUN TREE FROM TO [--base FILE] [--out FILE]

For a keep-going probe: which edited modules compiled without errors but export something different from the
base build?  Such an edit changed how a statement or instance elaborates, and users of tagged lemmas can break
far away.  RUN is the try run, TREE a checkout, FROM..TO the commits whose difference is the probe's edit.

Prints counts and writes the paths of edited, clean modules whose public object (hash x) differs from the base.
"""
import argparse, glob, json, os, shutil, subprocess, sys, tempfile

B = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = '1337isnot1337/bsd-further'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('run'); ap.add_argument('tree'); ap.add_argument('frm'); ap.add_argument('to')
    ap.add_argument('--base', default=''); ap.add_argument('--out', default='')
    a = ap.parse_args()
    base = a.base
    if not base:
        run = open(os.path.join(B, 'tools', 'base-run.txt')).read().split()[0].split(':')[0]
        base = os.path.join(B, 'tools', 'bases', run + '.json.zst')
    old = json.loads(subprocess.check_output(['zstd', '-dc', base]))['records']
    edited = {l[:-5].replace('/', '.') for l in subprocess.run(
        ['git', '-C', a.tree, 'diff', '--name-only', a.frm, a.to, '--', 'OAI'], capture_output=True,
        text=True).stdout.split() if l.endswith('.lean')}
    tmp = tempfile.mkdtemp(prefix=f'pubdiff-{a.run}-', dir=os.environ.get('TMPDIR', '/tmp'))
    try:
        subprocess.run(['gh', 'run', 'download', a.run, '-R', REPO, '-p', 'man-*', '-D', tmp], capture_output=True)
        new = {}
        for f in sorted(glob.glob(tmp + '/man-*/man-*.json')):
            m = json.load(open(f))
            comp = set(m.get('compiled', []))
            new.update({k: r for k, r in m.get('records', {}).items() if k in comp})
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    clean = {k: r for k, r in new.items() if not r.get('bad') and not r.get('taint')}
    pub = {k for k, r in clean.items() if k in old and r['x'] != old[k]['x']}
    print(f'compiled {len(new)}, without errors or tainted imports {len(clean)}; of those the public object '
          f'differs from the base in {len(pub)}: edited {len(pub & edited)}, not edited {len(pub - edited)}')
    print(f'edited and clean: {len(edited & set(clean))}; edited in all: {len(edited)}')
    if a.out:
        with open(a.out, 'w') as f:
            for k in sorted(pub & edited):
                f.write(k.replace('.', '/') + '.lean\n')


if __name__ == '__main__':
    main()

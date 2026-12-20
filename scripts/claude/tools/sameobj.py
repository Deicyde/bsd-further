#!/usr/bin/env python3
"""sameobj.py RUN [--base FILE]

For edits that should not change what a module exports (removing an unused `open`, an option line that repeats
the package default): compare the objects a try run compiled with the objects of the base build.

A module whose `.olean`, `.ir`, `.ir.sig` (hash x) and `.olean.private` (hash p) are byte-identical to the base
cannot affect any importer, so nothing else needs to be compiled.  Positions live in `.olean.server`, which is
not part of either hash.  Tested on Lean 4.34.1: dropping an unused `open` or `set_option autoImplicit false`
keeps both hashes; dropping an unused `variable` does not (hygienic binder names are renumbered).

  --base FILE   records of the base build (default: the packed base named in tools/base-run.txt)

Prints the modules that differ; exit code 1 if any does.
"""
import argparse, glob, json, os, subprocess, sys, tempfile, shutil

B = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = '1337isnot1337/bsd-further'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('run'); ap.add_argument('--base', default='')
    a = ap.parse_args()
    base = a.base
    if not base:
        run = open(os.path.join(B, 'tools', 'base-run.txt')).read().split()[0].split(':')[0]
        base = os.path.join(B, 'tools', 'bases', run + '.json.zst')
    old = json.loads(subprocess.check_output(['zstd', '-dc', base]))['records']
    tmp = tempfile.mkdtemp(prefix=f'sameobj-{a.run}-', dir=os.environ.get('TMPDIR', '/tmp'))
    try:
        subprocess.run(['gh', 'run', 'download', a.run, '-R', REPO, '-p', 'man-*', '-D', tmp], capture_output=True)
        new, failed = {}, {}
        for f in sorted(glob.glob(tmp + '/man-*/man-*.json')):
            m = json.load(open(f))
            comp = set(m.get('compiled', []))
            new.update({k: r for k, r in m.get('records', {}).items() if k in comp})
            failed.update(m.get('failed', {})); failed.update(m.get('kept', {}))
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    same = [k for k, r in new.items() if k in old and (r['x'], r['p']) == (old[k]['x'], old[k]['p'])]
    diff = sorted(k for k in new if k in old and k not in same)
    fresh = sorted(k for k in new if k not in old)
    print(f'compiled {len(new)}: identical objects {len(same)}, different {len(diff)}, not in the base {len(fresh)}, '
          f'failed {len(failed)}')
    for k in diff[:200]:
        which = ('public' if new[k]['x'] != old[k]['x'] else '') + (' private' if new[k]['p'] != old[k]['p'] else '')
        print('DIFF', k, which.strip())
    for k in sorted(failed)[:200]:
        print('FAILED', k)
    sys.exit(1 if diff or failed else 0)


if __name__ == '__main__':
    main()

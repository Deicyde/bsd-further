#!/usr/bin/env python3
"""applylane.py LANE [--base COMMIT] [--into WORKTREE]

Carry a lane's change (its worktree against the commit it started from) over to the integration worktree.

  deleted files     removed there too, whatever their text is now; skipped when already gone
  changed files     merged three-way; a file that conflicts or no longer exists keeps the integration text
  new files         added

One commit per lane.  Prints which files were skipped, so the cuts that lost a part can be looked at before
the build finds them.
"""
import argparse, os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mergedel

B = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def git(wt, *a, check=True, inp=None):
    r = subprocess.run(['git', '-C', wt, *a], capture_output=True, text=True, input=inp)
    if check and r.returncode:
        sys.exit(f'git {" ".join(a)}: {r.stderr[:2000]}')
    return r

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('lane')
    ap.add_argument('--base', default='fd534782')
    ap.add_argument('--into', default=f'{B}/wt/lanes')
    ap.add_argument('--cand', default='f6109a2d', help='commit of the tree the lanes are carried over to')
    ap.add_argument('--drop', action='append', default=[], help='path to leave out (repeatable)')
    ap.add_argument('--message', default='', help='commit message (default: lane NAME)')
    a = ap.parse_args()
    src, dst = f'{B}/wt/{a.lane}', a.into
    if git(dst, 'status', '--porcelain').stdout.strip():
        sys.exit(f'{dst} has changes')
    git(src, 'add', '-A', '-N', '.')
    status = [l.split('\t') for l in git(src, 'diff', '--no-renames', '--name-status', a.base, '--', 'OAI').stdout.splitlines()]
    gone, missing, dropped, excl = [], [], [], []
    for st, path in status:
        there = os.path.exists(os.path.join(dst, path))
        if path in a.drop:
            dropped.append(path); excl.append(path)
        elif st == 'D':
            excl.append(path)
            if there:
                git(dst, 'rm', '-q', path)
            else:
                gone.append(path)
        elif st == 'M' and not there:
            missing.append(path); excl.append(path)
    patch = git(src, 'diff', '--no-renames', '--binary', a.base, '--', 'OAI').stdout
    args = ['apply', '--3way', '--index']
    for p in excl:
        args.append(f'--exclude={p}')
    r = git(dst, *args, check=False, inp=patch)
    errs = [l for l in r.stderr.splitlines() if l.startswith('error:')]
    unmerged = git(dst, 'diff', '--name-only', '--diff-filter=U').stdout.split()
    if errs and not unmerged:
        git(dst, 'reset', '-q', '--hard', 'HEAD')
        print(f'{a.lane}: NOT applied'); print('\n'.join(errs[:20])); sys.exit(1)
    # settle what is only a deletion on one side; an open hunk keeps the integration text and is reported
    real, over, settled = [], [], []
    for p in unmerged:
        b0 = git(dst, 'rev-parse', f'{a.base}:{p}', check=False).stdout.strip()
        b1 = git(dst, 'rev-parse', f'{a.cand}:{p}', check=False).stdout.strip()
        base = git(dst, 'show', f'{a.base}:{p}').stdout.splitlines(keepends=True)
        ours = git(dst, 'show', f':2:{p}').stdout.splitlines(keepends=True)
        with open(os.path.join(src, p), encoding='utf-8') as f:
            theirs = f.readlines()
        text, n = mergedel.merge(ours, base, theirs)
        with open(os.path.join(dst, p), 'w', encoding='utf-8') as g:
            g.writelines(text)
        if n == 0:
            settled.append(p)
        elif b0 and b0 == b1:
            over.append(f'{p} ({n} open)')
        else:
            real.append(f'{p} ({n} open)')
        git(dst, 'add', p)
    unmerged = real
    if not git(dst, 'status', '--porcelain').stdout.strip():
        print(f'{a.lane}: nothing left to apply (already there)')
    else:
        git(dst, '-c', 'user.name=Claude', '-c', 'user.email=noreply@anthropic.com', 'commit', '-q', '-m', a.message or f'lane {a.lane}')
        print(f'{a.lane}: ' + git(dst, 'show', '--shortstat', '--format=', 'HEAD').stdout.strip())
    for title, xs in (('conflict with main, open hunks keep the integration text', unmerged),
                      ('conflict settled as deletions on one side', settled),
                      ('conflict with an earlier lane, open hunks keep the earlier text', over),
                      ('changed by the lane but gone here', missing),
                      ('deleted by the lane, already gone', gone), ('left out on request', dropped)):
        if xs:
            print(f'  {title}: {len(xs)}')
            for x in xs[:40]:
                print('    ' + x)

if __name__ == '__main__':
    main()

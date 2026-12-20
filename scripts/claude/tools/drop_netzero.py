#!/usr/bin/env python3
"""drop_netzero.py WORKTREE BASE [--apply]

A modified upstream file gets the notice line as its first line.  When an edit removes one line from a file that
had no notice yet, the file ends up as long as before.  This lists the files of WORKTREE (uncommitted state
against commit BASE) whose net line change is zero or positive and, with --apply, restores them from BASE.
"""
import argparse, subprocess, sys


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('wt'); ap.add_argument('base'); ap.add_argument('--apply', action='store_true')
    a = ap.parse_args()
    out = subprocess.check_output(['git', '-C', a.wt, 'diff', '--numstat', a.base, '--', 'OAI'], text=True)
    back, net, kept = [], 0, 0
    for line in out.splitlines():
        add, rem, path = line.split('\t')
        if add == '-':
            continue
        if int(add) - int(rem) >= 0:
            back.append(path)
        else:
            net += int(add) - int(rem); kept += 1
    print(f'{kept} files keep their change (net {net} lines); {len(back)} files gain nothing')
    if a.apply and back:
        for i in range(0, len(back), 200):
            subprocess.check_call(['git', '-C', a.wt, 'checkout', a.base, '--'] + back[i:i + 200])
        print(f'restored {len(back)} files from {a.base}')


if __name__ == '__main__':
    main()

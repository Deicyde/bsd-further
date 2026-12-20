#!/usr/bin/env python3
"""add_header.py WORKTREE [BASE]: give every Lean file under OAI that differs from BASE (default HEAD) the
project's notice line as its first line, unless it has it already.  New files are left alone."""
import subprocess, sys
H = '/- Modified by the bsd-further project from OpenAI Math, result 386. -/\n'
wt = sys.argv[1]; base = sys.argv[2] if len(sys.argv) > 2 else 'HEAD'
names = subprocess.run(['git', '-C', wt, 'diff', '--name-only', '--diff-filter=M', base, '--', 'OAI'],
                       capture_output=True, text=True, check=True).stdout.split('\n')
n = 0
for f in names:
    if not f.endswith('.lean'):
        continue
    p = f'{wt}/{f}'
    s = open(p, encoding='utf-8').read()
    if 'Modified by the bsd-further project' in s[:400]:
        continue
    open(p, 'w', encoding='utf-8').write(H + s)
    n += 1
print(n, 'headers added')

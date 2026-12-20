#!/usr/bin/env python3
"""warn.py OUT.tsv LOGDIR... : read compiler logs (one text file per module) and write one row per warning:
file, line, column, kind, first line of the message, rest of the message (\\n as literal).  Prints counts by kind."""
import collections, glob, os, re, sys
HEAD = re.compile(r'^(OAI/\S+?\.lean):(\d+):(\d+): (warning|error)(?:\([^)]*\))?: (.*)$')
KINDS = [
    ('unused-tactic', re.compile(r'Unused tactic linter|tactic does nothing')),
    ('unreachable-tactic', re.compile(r'never executed')),
    ('unused-variable', re.compile(r'is not explicitly referenced|unused variable')),
    ('unused-simp-arg', re.compile(r'simp argument is unused|unused simp arg')),
    ('sorry', re.compile(r'declaration uses .sorry.')),
    ('unused-section-var', re.compile(r'automatically included section variable')),
    ('deprecated', re.compile(r'deprecated')),
    ('simpa', re.compile(r'simpa|try .simp. instead')),
    ('unused-have', re.compile(r'unnecessary have|unused have|haveI|unusedHavesSuffices')),
    ('seq-focus', re.compile(r'<;>')),
    ('set-option', re.compile(r'set_option')),
]
out = sys.argv[1]; n = collections.Counter(); files = 0
with open(out, 'w') as o:
    for d in sys.argv[2:]:
        for f in glob.glob(os.path.join(d, '**', '*.log'), recursive=True):
            files += 1
            cur = None
            def flush():
                if cur and cur[3] == 'warning':
                    kind = next((k for k, r in KINDS if r.search(cur[4]) or r.search(cur[5][:300])), 'other')
                    n[kind] += 1
                    o.write('\t'.join([cur[0], cur[1], cur[2], kind, cur[4], cur[5].replace('\t', ' ').replace('\n', '\\n')]) + '\n')
            for ln in open(f, errors='replace'):
                m = HEAD.match(ln)
                if m:
                    flush(); cur = [m.group(1), m.group(2), m.group(3), m.group(4), m.group(5), '']
                elif cur:
                    cur[5] += ln
            flush()
print(files, 'logs;', sum(n.values()), 'warnings')
for k, v in n.most_common(): print(f'{v:8d} {k}')

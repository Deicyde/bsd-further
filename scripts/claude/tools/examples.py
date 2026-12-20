#!/usr/bin/env python3
"""Remove `example` commands: they add nothing to the environment.

usage: examples.py REPO [--apply]

An example starts at a column-0 line whose command keyword is `example` (after modifiers and attributes on the
same line, or attribute / doc-comment lines directly above) and ends before the next column-0 line that starts
another command.  Files where that end cannot be told are left alone and listed.
"""
import os, re, sys

NOTICE = '/- Modified by the bsd-further project from OpenAI Math, result 386. -/'
START = re.compile(r'^(?:(?:private|protected|noncomputable|unsafe|partial|public|meta|nonrec)\s+|@\[[^\]]*\]\s*)*example\b')
CMD = re.compile(r'^(?:@\[|/--|/-!|/-|--|#|(?:public|private|protected|noncomputable|unsafe|partial|meta|nonrec|scoped|local|'
                 r'theorem|lemma|def|abbrev|instance|structure|class|inductive|example|namespace|section|end|open|export|'
                 r'variable|universe|attribute|set_option|omit|include|macro|macro_rules|syntax|notation|infix|infixl|infixr|'
                 r'prefix|postfix|elab|elab_rules|initialize|builtin_initialize|declare_syntax_cat|deriving|mutual|alias|'
                 r'irreducible_def|opaque|axiom|register_simp_attr|register_label_attr|declare_aesop_rule_sets|add_decl_doc|'
                 r'assert_not_exists|suppress_compilation|unseal|seal|run_cmd|run_meta|library_note|compile_inductive|'
                 r'notation3|binder_predicate|unif_hint|import|module|termination_by|decreasing_by)\b)')

def process(path, apply):
    lines = open(path, encoding='utf-8').read().split('\n')
    out, i, removed, n, depth = [], 0, 0, 0, 0
    while i < len(lines):
        if depth == 0 and START.match(lines[i]):
            # attribute or doc-comment lines directly above belong to the example
            k = len(out)
            while k > 0 and (re.match(r'^@\[[^\]]*\]\s*$', out[k-1])):
                k -= 1
            if k > 0 and out[k-1].rstrip().endswith('-/'):
                j = k - 1
                while j >= 0 and not out[j].startswith('/--'):
                    if out[j].startswith('/-') or (j < k - 1 and out[j].rstrip().endswith('-/')):
                        j = -1; break
                    j -= 1
                if j >= 0: k = j
            e = i + 1
            while e < len(lines):
                l = lines[e]
                if l and not l[0].isspace():
                    if CMD.match(l): break
                    return None, 0, 0   # a column-0 line that is no command: unclear
                e += 1
            # `termination_by` and `decreasing_by` at column 0 continue the example
            while e < len(lines) and re.match(r'^(termination_by|decreasing_by)\b', lines[e]):
                e += 1
                while e < len(lines) and (not lines[e] or lines[e][0].isspace()): e += 1
            removed += (e - i) + (len(out) - k)
            del out[k:]
            n += 1
            # keep one blank line between the neighbours
            while out and out[-1] == '' and e < len(lines) and lines[e] == '': out.pop(); removed += 1
            i = e
            continue
        depth = max(0, depth + len(re.findall(r'/-', lines[i])) - len(re.findall(r'-/', lines[i])))
        out.append(lines[i]); i += 1
    if n and apply:
        if NOTICE not in out[:3]: out.insert(0, NOTICE)
        open(path, 'w', encoding='utf-8').write('\n'.join(out))
    return n, removed, len(lines)

def main():
    repo = sys.argv[1]; apply = '--apply' in sys.argv
    tot = totl = files = 0; unclear = []
    for root, dirs, fs in os.walk(os.path.join(repo, 'OAI')):
        for f in sorted(fs):
            if not f.endswith('.lean'): continue
            p = os.path.join(root, f)
            n, r, _ = process(p, apply)
            if n is None: unclear.append(os.path.relpath(p, repo)); continue
            if n: tot += n; totl += r; files += 1
    print(f'{tot} examples in {files} files, {totl} lines' + (' removed' if apply else ' (dry run)'))
    for u in unclear: print('unclear:', u)

main()

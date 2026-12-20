#!/usr/bin/env python3
"""rm_default_options.py TREE [--apply]

Remove `set_option autoImplicit false` lines.  The package sets this option for every module (lakefile.lean,
`leanOptions := #[⟨`autoImplicit, false⟩]`), so the line changes nothing unless the file switched the option on
earlier.  A blank line that would end up next to another blank line, or at the very start of the remaining
text, goes too.  Files that also contain `set_option autoImplicit true` are left alone.
"""
import os, sys

LINE = 'set_option autoImplicit false\n'

def main():
    tree = sys.argv[1]
    apply = '--apply' in sys.argv
    files = removed = blanks = skipped = 0
    for root, _, names in os.walk(os.path.join(tree, 'OAI')):
        for n in names:
            if not n.endswith('.lean'):
                continue
            p = os.path.join(root, n)
            with open(p, encoding='utf-8') as f:
                ls = f.readlines()
            if LINE not in ls:
                continue
            if any(l.strip().startswith('set_option autoImplicit true') for l in ls):
                skipped += 1
                continue
            out, i, k, b = [], 0, 0, 0
            while i < len(ls):
                if ls[i] == LINE:
                    k += 1
                    nxt = ls[i + 1] if i + 1 < len(ls) else ''
                    if out and out[-1].strip() == '' and nxt.strip() == '':
                        i += 1          # skip the blank line that follows as well
                        b += 1
                else:
                    out.append(ls[i])
                i += 1
            files += 1; removed += k; blanks += b
            if apply:
                with open(p, 'w', encoding='utf-8') as f:
                    f.writelines(out)
    print(f'{files} files, {removed} option lines, {blanks} blank lines, {skipped} files skipped' + ('' if apply else ' (dry run)'))

if __name__ == '__main__':
    main()

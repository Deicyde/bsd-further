#!/usr/bin/env python3
"""rm_opens.py TREE FINDINGS_DIR [--apply] [--keep FILE]

Remove `open` lines that the open-namespace linter (tools/lint/Opens.lean) found to be unused.

FINDINGS_DIR holds the opens-*.tsv files of a lint run over TREE:
  file, line, column, line of the command, index, count, form, namespace, used, dup, syn, inst, kinds, why

A line goes only when
  * it holds the whole command and nothing else: `open A B`, `open scoped A`, or one of those followed by `in`;
  * the linter reported every namespace on it;
  * each namespace is either open already (dup) or has no evidence of use (used, syn and inst all 0) while the
    scoped extensions that hold entries for it are all of a kind the linter checks (instances, syntax).
A blank line that would end up next to another blank line goes too.

--keep FILE   file with paths (one per line) that must not be edited, for example the modules that failed
              to compile after an earlier removal.

Prints the count, and with --apply rewrites the files.  The compiler is the judge of the result.
"""
import collections, csv, glob, os, re, sys

# scoped extensions whose effect the linter looks for
CHECKED = {
    'Lean.Meta.instanceExtension',                             # inst
    'Lean.Parser.parserExtension', 'Lean.Elab.macroAttribute',  # syn: the syntax kinds are declared in the namespace
    'Lean.Elab.Term.termElabAttribute', 'Lean.Elab.Command.commandElabAttribute',
    'Lean.Elab.Tactic.tacticElabAttribute',
    'Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute',    # printing only
    'Lean.PrettyPrinter.Delaborator.delabAttribute',
    'Lean.PrettyPrinter.parenthesizerAttribute', 'Lean.PrettyPrinter.formatterAttribute',
}
NAME = re.compile(r"^[A-Za-z_«][\w.«»'!?]*$")


def parse(line):
    """(scoped, names, in) of a line that is one plain open command, else None."""
    t = line.split()
    if len(t) < 2 or t[0] != 'open' or line[:5] != 'open ':
        return None
    scoped = t[1] == 'scoped'
    has_in = t[-1] == 'in'
    names = t[(2 if scoped else 1):(-1 if has_in else None)]
    if not names or any(not NAME.match(x) or x in ('hiding', 'renaming', 'in', 'scoped') for x in names):
        return None
    return scoped, names, has_in


def main():
    tree, fdir = sys.argv[1], sys.argv[2]
    apply = '--apply' in sys.argv
    keep = set()
    if '--keep' in sys.argv:
        keep = {l.strip() for l in open(sys.argv[sys.argv.index('--keep') + 1]) if l.strip()}
    cmds = collections.defaultdict(dict)            # (file, cmd line) -> idx -> row
    for p in sorted(glob.glob(os.path.join(fdir, '**', 'opens-*.tsv'), recursive=True)):
        with open(p, encoding='utf-8') as f:
            for row in csv.reader(f, delimiter='\t', quoting=csv.QUOTE_NONE):
                if len(row) < 14:
                    continue
                cmds[(row[0], int(row[3]))][int(row[4])] = row
    stats = collections.Counter()
    per_file = collections.defaultdict(list)
    for (path, line), items in cmds.items():
        stats['commands'] += 1
        n = int(next(iter(items.values()))[5])
        if len(items) != n:
            stats['not all namespaces reported'] += 1
            continue
        ok = True
        for row in items.values():
            used, dup, syn, inst = (row[8] == '1', row[9] == '1', row[10] == '1', row[11] == '1')
            kinds = {k for k in row[12].split(',') if k}
            if dup:
                continue
            if used or syn or inst:
                ok = False; stats['in use'] += 1; break
            if not kinds <= CHECKED:
                ok = False; stats['has scoped entries of a kind that is not checked'] += 1; break
        if ok:
            per_file[path].append((line, n, [r[6] for r in items.values()][0]))
    files = lines = blanks = 0
    for path, todo in sorted(per_file.items()):
        if path in keep:
            stats['kept on request'] += len(todo)
            continue
        full = os.path.join(tree, path)
        with open(full, encoding='utf-8') as f:
            ls = f.readlines()
        drop = set()
        for line, n, form in todo:
            if line < 1 or line > len(ls):
                stats['line out of range'] += 1; continue
            m = parse(ls[line - 1])
            if not m or len(m[1]) != n:
                stats['command is not one plain line'] += 1; continue
            if m[2] != form.startswith('in-') or m[0] != form.endswith('scoped'):
                stats['line does not match the reported form'] += 1; continue
            drop.add(line - 1)
        if not drop:
            continue
        out, b, i = [], 0, 0
        while i < len(ls):
            if i in drop:
                j = i
                while j in drop:
                    j += 1
                if out and out[-1].strip() == '' and j < len(ls) and ls[j].strip() == '':
                    j += 1; b += 1         # the blank line after the removed block
                i = j
                continue
            out.append(ls[i]); i += 1
        files += 1; lines += len(drop); blanks += b
        if apply:
            with open(full, 'w', encoding='utf-8') as f:
                f.writelines(out)
    print(f'{files} files, {lines} open lines, {blanks} blank lines' + ('' if apply else ' (dry run)'))
    for k, v in sorted(stats.items()):
        print(f'  {k}: {v}')


if __name__ == '__main__':
    main()

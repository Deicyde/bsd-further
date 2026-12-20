#!/usr/bin/env bash
# import-tree.sh TREE [SOURCE_REPO]
#
# Put a candidate tree of another worker on branch claude/try/prune1 for a full build.  TREE is a tree id in
# SOURCE_REPO (default /home/cinna/bsd-reduced, which is only read).  The new commit sits on origin/main, holds
# exactly that tree, and gets the build files on top.  The previous branch head is kept as branch prune1-prev.
set -euo pipefail
TREE=${1:?tree id}
SRC=${2:-/home/cinna/bsd-reduced}
B=/home/cinna/.cache/agent-work/bsd-claude
WT=$B/wt/prune1
test "$(git -C "$SRC" cat-file -t "$TREE")" = tree
# copy the objects of the tree (most are already here; the rest is small)
git -C "$SRC" rev-list --objects "$TREE" | cut -d' ' -f1 | git -C "$SRC" pack-objects --stdout -q \
  | git -C "$B/repo" index-pack --stdin --fix-thin >/dev/null
git -C "$WT" fetch -q origin main
test -z "$(git -C "$WT" status --porcelain)" || { echo "worktree $WT has changes"; exit 1; }
git -C "$WT" branch -f prune1-prev HEAD
git -C "$WT" checkout -q -B claude/try/prune1 origin/main
git -C "$WT" read-tree -u --reset "$TREE"
if [ -n "$(git -C "$WT" status --porcelain)" ]; then
  git -C "$WT" commit -q -m "Candidate tree ${TREE:0:8} with the unused declarations removed"
fi
# the build files that are not part of main
git -C "$WT" checkout -q 526256d7 -- .github/actions/claude-build .github/workflows/claude-build.yml scripts/claude
git -C "$WT" rm -q -r --cached --ignore-unmatch scripts/claude/__pycache__ >/dev/null
rm -rf "$B/wt/prune1/scripts/claude/__pycache__"
git -C "$WT" add -A .github/actions/claude-build .github/workflows/claude-build.yml scripts/claude
git -C "$WT" commit -q -m "Add the wave build files"
git -C "$WT" log --oneline -3 | cat
git -C "$WT" diff --shortstat origin/main -- OAI | cat

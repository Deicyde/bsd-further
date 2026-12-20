#!/usr/bin/env bash
# lanes_all.sh COMMIT [LOG]
# Rebuild the integration branch (worktree wt/lanes, branch claude/try/lanes) on COMMIT: one commit per lane,
# then the hand merges, then the notice line on newly modified files.  The previous head is kept as lanes-prev.
set -uo pipefail
C=${1:?commit to build on}
B=/home/cinna/.cache/agent-work/bsd-claude
L=${2:-/tmp/claude-1000/s/789677264400/scratchpad/applylanes.log}
W=$B/wt/lanes
git -C "$W" branch -f lanes-prev HEAD
git -C "$W" reset -q --hard "$C"
ap() { python3 "$B/tools/applylane.py" "$@" --cand "$C" >> "$L" 2>&1; }
: > "$L"
ap hyps      --message "Drop an unused hypothesis of the private lemma nick"
ap metadead  --message "Remove tactic code that nothing calls" \
  --drop OAI/NumberTheory/HeckeWeil/Money/Driver.lean --drop OAI/NumberTheory/HeckeWeil/Money/Parse.lean \
  --drop OAI/NumberTheory/HeckeWeil/Money/Scope.lean --drop OAI/NumberTheory/EllipticRank/Inv/Grains.lean \
  --drop OAI/NumberTheory/EllipticRank/Inv/Grains/Solve.lean --drop OAI/NumberTheory/EllipticRank/Inv/Pay.lean
ap money     --message "Trim the money tactic to the stages its calls use"
ap cashfam   --message "Run pay on mcash and delete the grains tactic"
ap fhecke    --message "Drop unused structure fields under HeckeWeil"
ap smallcuts --message "Remove unused forwarders, the Gentle machinery and small unused fields"
ap fra       --message "Drop unused structure fields in RADCOM C03 and C04"
ap frb       --message "Drop unused structure fields in RADCOM C05 to C10 and Cat"
ap frc       --message "Drop unused structure fields in RADCOM C11 to C14 and Mix"
ap twins     --message "Keep one of each pair of theorems with the same statement"
ap pp        --message "Call the interval theorems directly and drop the class that forwarded them"
ap frank     --message "Drop unused structure fields under RankCircuits and EllipticRank" \
  --drop OAI/NumberTheory/RankCircuits/Flow/Raw.lean --drop OAI/NumberTheory/RankCircuits/DeskTheory/Core.lean
grep -v "^    " "$L" | grep -v "settled\|already gone\|left out" | cut -c1-150
grep " open)" "$L"
python3 "$B/tools/lanes_handfix.py" "$W"
python3 "$B/tools/add_header.py" "$W" "$C"
git -C "$W" -c user.name=Claude -c user.email=noreply@anthropic.com commit -q -am "Settle the places where two changes met" 
# What the first full compile showed to be in use (money stages, the Gentle machinery, legal_fly₂, depth_ok,
# an instance a later instance copies, neg_one_mem, M_pos, four calls that need the parent structure by name).
# The commit is kept as branch lanes-fix1; on a newer base it may need a hand merge.
git -C "$W" -c user.name=Claude -c user.email=noreply@anthropic.com cherry-pick lanes-fix1 >> "$L" 2>&1 \
  || echo "cherry-pick of lanes-fix1 needs a hand merge (see $L)"
git -C "$W" diff --shortstat "$C" HEAD -- OAI | cat
find "$W/OAI" -name '*.lean' | wc -l

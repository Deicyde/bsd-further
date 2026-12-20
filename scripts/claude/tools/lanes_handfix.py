#!/usr/bin/env python3
"""lanes_handfix.py WORKTREE: the hand merges that applylane.py leaves open, as exact text replacements.
Each replacement must match exactly once; a miss is reported and skipped, so a moved target shows up at once."""
import sys
wt = sys.argv[1]
R = 'OAI/NumberTheory/BSD/RADCOM/'
FIX = [
 (R+'C12/Diag/Flat.lean', 'export Laws (zero one mul unique congr price_iff price wit nl_wit_iff graph arr)',
  'export Laws (zero one mul unique congr price wit nl_wit_iff graph)'),
 (R+'Join/Part24.lean', 'C10.queryService C10.Kernel.service C10.Sweep.service\n    C10.PP.theory C10.Room.signalStep',
  'C10.queryService C10.Sweep.service\n    C10.Room.signalStep'),
 (R+'Join/Part24.lean', 'C10.gatewayService C10.Transfer.intervalTheorems C10.assembly', 'C10.gatewayService C10.assembly'),
 ('OAI/NumberTheory/EllipticRank/Inv/Spacing.lean',
  'theorem H_pos : 0 < s.H := by grains s.grain\ntheorem B_pos : 0 < s.B := by grains s.grain [s.B_ge]',
  'theorem H_pos : 0 < s.H := by mcash only [s.grain]\ntheorem B_pos : 0 < s.B := by mcash only [s.grain, s.B_ge]'),
 (R+'Hub/Spine.lean', "    ⟨primes .E _, primes .M _, hG, haar', trc', sat⟩\n  obtain ⟨mix, _, _, _, _⟩ :=",
  "    ⟨primes .E _, hG, haar', trc', sat⟩\n  obtain ⟨mix, _, _, _, _⟩ :="),
 (R+'C05/GridLaw/API.lean', '''theorem measurable (hf : C.Good f) : Measurable (C.lim f) := C.measurable hf

theorem integrable (hf : C.Good f) : Integrable (C.lim f) C.μ := C.integrable hf

theorem tends_avg (hf : C.Good f) :
    Tendsto (fun i ↦ (D i).avg (f i)) l (𝓝 (avg C.μ (C.lim f))) :=
  C.tends_avg hf
''', ''),
 (R+'Mix/TransferSplit.lean', 'exact ⟨M.im_le, M.wall_mono, M.im_le_at⟩', 'exact ⟨h.im_le, h.wall_mono, h.im_le_at⟩'),
 ('OAI/NumberTheory/RankCircuits/EC/Sampling.lean', '∃ f, E.Flat w d z f ∧', '∃ f, E.Flat d z f ∧'),
]
bad = 0
for path, old, new in FIX:
    p = f'{wt}/{path}'
    s = open(p, encoding='utf-8').read()
    if s.count(old) != 1:
        bad += 1; print(f'MISS ({s.count(old)} matches): {path}: {old[:70]!r}'); continue
    open(p, 'w', encoding='utf-8').write(s.replace(old, new))
print(f'{len(FIX) - bad} of {len(FIX)} hand merges applied')

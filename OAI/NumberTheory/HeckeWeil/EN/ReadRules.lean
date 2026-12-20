/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.GradeGeometry

/-!
# Reading inequalities

Entropy respects fiber relabeling; it is subadditive, and submodular on
overlapping coordinate readings whose union covers the label. Here we prove the
inequalities using contraction under grading.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter Topology AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

lemma entropy_limit (x : G (A ×ₑ B)) :
    Tendsto (fun t => -pair (reading G A B t) x / t) atTop (𝓝 (entropy x)) := by
  rw [entropy_eq]
  refine (tendsto_pair_apply (readDir G A B) x).neg.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [readDir_apply _ _ _ ht, neg_div]

/-- Change of fiber coordinates fixes the reading ray. -/
lemma reading_change (p : Gate (A ×ₑ B) (C ×ₑ D)) (g : Gate A C)
    (hp : ∀ i a, (p i a).1 = g i a.1) {t} (ht : 0 ≤ t) :
    p.act (reading G A B t) = reading G C D t := by
  rw [reading, reading, ← anchor_zero, ← anchor_zero,
    p.pad_of_ctrl (fun q => G.control q ht) g hp, Gate.act_anchor]

lemma entropy_change (p : Gate (A ×ₑ B) (C ×ₑ D)) (g : Gate A C)
    (hp : ∀ i a, (p i a).1 = g i a.1) (x : G (A ×ₑ B)) :
    entropy (p.act x) = entropy x := by
  apply tendsto_nhds_unique_of_eventuallyEq (entropy_limit _) (entropy_limit _)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← reading_change p g hp ht, Gate.pair_act]

lemma entropy_congr_gate {E : Reg s} (x : G E)
    (p : Gate E (A ×ₑ B)) (q : Gate E (C ×ₑ D)) (g : Gate A C)
    (h : ∀ i a, (q i a).1 = g i (p i a).1) :
    entropy (p.act x) = entropy (q.act x) := by
  simpa using (entropy_change (p.symm.trans q) g (by simp [h]) (p.act x)).symm

lemma entropy_le (x y : G (A ×ₑ B))
    (h : ∀ t, dist (reading G A B t) x ≤ dist (reading G A B t) y) :
    entropy x ≤ entropy y := by
  apply le_of_tendsto_of_tendsto (tendsto_entropy x) (tendsto_entropy y)
  filter_upwards [eventually_ge_atTop 0] with t ht
  gcongr; exact h _

lemma dist_grade_left (a : G A) (b : G B) (x : G (A ×ₑ B)) :
    dist (a ⊗ₑ b) ((grade x).1 ⊗ₑ (grade x).2) ≤ dist (a ⊗ₑ b) x := by
  simpa [dist_comm] using grade_bound x le_rfl a b

/-- Subadditivity for whole register: `H(AB) ≤ H(A) + H(B)`. Grade by `A`:
`H(A)` and `H(AB)` unchanged, `H(B)` can only decrease; equality after grading. -/
lemma entropy_both (x : G (A ×ₑ B)) :
    -len x ≤ entropy x + entropy ((Gate.swap _ _).act x) := by
  rw [grade_entropy x, ← grade_len x, neg_add, add_le_add_iff_left,
    ← entropy_tensor (grade x).2 (grade x).1, ← Gate.act_swap]
  refine entropy_le _ _ (fun t => ?_)
  rw [reading, ← Gate.act_swap, Gate.dist_act, Gate.dist_act]
  exact dist_grade_left ..

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

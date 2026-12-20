/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Splice

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo

variable {X Y : Type} [Fintype X]

public lemma Sparse.normSum [Fintype Y] {V : Quad X Y → ℂ} (h : Sparse V) :
    ∑ z, ‖V z‖ ≤ (Nat.card X : ℝ)^2 * (Nat.card Y : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Y)]
  rw [show (Nat.card X : ℝ)^2 * (Nat.card Y : ℝ) =
    ∑ _ : X × X, ∑ _ : Y, (1:ℝ) by simp [Nat.card_eq_fintype_card, sq]]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun r _ => ?_
  by_cases he : ∃ t, V (x,r,t) ≠ 0
  · obtain ⟨t,ht⟩ := he
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · rcases h.sign (x,r,t) with h' | h' | h' <;> simp [h']
    · exact fun u _ hne => norm_eq_zero.mpr (by
        by_contra h'
        exact hne (h.unique x r u t h' ht))
  push Not at he
  simp [he]

end OAI.NumberTheory.RankCircuits.Geo

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Motion

open Real OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Geo Knot
open scoped Classical

variable {S : Type} {v : AbsoluteValue ℂ ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) {τ d : ℝ} {site : Knot → S}
    {X : Type} [Fintype X] [Nonempty X]

/-- Exact wire distances along the three-point segment. -/
@[expose] public def ExactSegment (site : Knot → S) (τ d : ℝ) : Prop :=
  ∀ i j, p.dist (site i) (site j) = |coord τ i - coord τ j| * d

/-- Sparse four-terminal decomposition for exact wire distances. -/
public lemma sparse_splice (hτ : τ ∈ Set.Icc 0 1)
    (hex : ExactSegment p site τ d) (s : ℝ) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → ℂ),
      V + V' = tmul (wire X ℂ) (wire Y ℂ) ∧ Sparse V ∧ Sparse V' ∧
      vol Y ≤ exp (vol X) ∧
      Routes p V site τ s 0 L ∧ Routes p V' site τ s 0 R := by
  have hn : Near p.dist site τ d 0 := fun i j => by rw [hex]; simp
  simpa only [mul_zero] using Geo.splice p hτ hn s (le_refl (vol X))

end OAI.NumberTheory.BSD.RADCOM.TPM.Motion

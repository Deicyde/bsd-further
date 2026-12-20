/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Words
public import OAI.NumberTheory.HeckeWeil.T.Width.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K X : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

variable {s : Finset E} {w : ℝ} {V : View E X} {n : ℕ}
variable {I : Type} [Fintype I] {T : I → X → K}

namespace Rules

variable (h : Rules C p)
include h

lemma le_of_groupWord (hw : 0 ≤ w) {u : ℝ} (hc : Crude p s u) (hv : V.supp ⊆ s)
    (hb : ∀ n (a : Counts I n), p.vval (V.pow n) (groupWord T a) ≤
      bill w (fun i => p.vval V (T i)) a) :
    p.vval V (∑ i, T i) ≤ soft w (fun i => p.vval V (T i)) := by
  refine le_of_counts I u fun n => ?_
  rw [bills, ← h.vval_pow, sum_groupWord]
  exact hc.vbound ((V.supp_pow n).trans hv) _ fun a =>
    (hb n a).trans (OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft hw _ a)

lemma fold (hc : Crude p s w) : Fold p s w := by
  refine ⟨hc.nonneg, ?_⟩
  intro X I _ _ L hL T
  simp_rw [← h.vval_view]
  apply h.le_of_groupWord (V := L.view) hc.nonneg hc hL
  intro n a
  cases isEmpty_or_nonempty (Cell a) with
  | inl => simp [groupWord, h.vval_zero]
  | inr hn =>
    let f : Cell a := Classical.choice hn
    rw [bill_eq _ _ f]
    refine hc.vbound ((L.view.supp_pow n).trans hL) (fun g : Cell a => word T g.val)
      (fun g => le_of_eq ?_)
    exact (h.vval_pi _ _).trans (Cell.sum_eq g f (fun i => p.vval L.view (T i)))

end Rules

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Padded width: block-sum width plus erasure allowance. -/
def Tariff.pad (C : Tariff K) (s : Finset E) := width s + C.c + s.card * C.c

lemma Price.split (P : Price E C) (hs : s.Nonempty) : Split P.book s (width s + C.c) :=
  P.direct_book.split hs

lemma Price.fold (P : Price E C) (hs : s.Nonempty) : Fold P.book s (C.pad s) :=
  P.rules.fold ((P.split hs).crude P.rules (add_nonneg (Width.nonneg _) C.c_nonneg))

end OAI.NumberTheory.HeckeWeil.T

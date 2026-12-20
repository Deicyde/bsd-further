/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Erase
public import OAI.NumberTheory.HeckeWeil.T.Gets.Supply

/-!
# Finite branch summation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R} {c : ℝ}

open Ctx

namespace Gets

lemma k_branches (na : ¬ C.arch) {I : Type} [Finite I] {g : I → Gen K R} (hh : h.In s)
    (p : ∀ i, Gets C r s c (g i) h) {k}
    (q : Gets C r s 0 k (concat s g)) :
    Gets C r s (c + 2 * C.unit r s * Real.log (Nat.card I)) k h := by
  refine (q.k_trans ((k_concat p).k_trans (k_supply hh I))).k_mono ?_
  rw [zero_add]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _))
  rw [zone, Width.cloud_rule, C.c_nonarch na]
  have h := C.unit_nonneg r s
  unfold Tariff.unit tariffUnit at *
  rw [C.c_nonarch na] at *
  linarith

lemma k_fork (na : ¬ C.arch) {I : Type} [Finite I] {g : I → Gen K R} (hh : h.In s)
    (p : ∀ i, Gets C r s c (g i) h) (ht : t ⊆ s) :
    Gets C r s (c + 2 * C.unit r s * Real.log (Nat.card I)) (concat t g) h :=
  k_branches na hh p (k_trim na (fun i => (p i).outIn) ht)

lemma k_sum (na : ¬ C.arch) (hg : g.In s) (hh : h.In s)
    {I : Type} [Fintype I] (T : I → Matrix R g.X K) (he : g.T = ∑ i, T i)
    (p : ∀ i, Gets C r s c (g.set (T i)) h) :
    Gets C r s (c + 2 * C.unit r s * Real.log (Nat.card I)) g h :=
  k_branches na hh p (k_merge na hg T he)

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T

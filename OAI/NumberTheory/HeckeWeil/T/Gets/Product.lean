/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Mono

/-!
# Comparison and tensor products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {K R D X : Type} [Field K] [Finite R] [Finite D] [Finite X]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c d : ℝ}

namespace Ctx

/-- Context matrix reducing test of product to test of right factor. -/
def tensorIn (g : Gen K R) (A : Matrix X (R × D) K) :
    Matrix (X × Option g.X) D K :=
  Matrix.of fun i j => i.2.elim 0 fun x => ∑ᶠ k, A i.1 (k, j) * g.T k x

/-- Context bypass tensor. -/
def tensorElse (g : Gen K R) (B : X → K) (i : X × Option g.X) :=
  if i.2 = none then B i.1 else 0

lemma test_prod (P : Price Site C) (r : ℝ) (s : Finset Plane)
    (V : View Site X) u A B (g : Gen K R) (j : Gen K D) c :
    test P r s V u A B (g.prod j) c =
    test P r s (vw r s V g) (wgt u g 0) (tensorIn g A) (tensorElse g B) j c := by
  let e : X × Option (g.prod j).X → (X × Option g.X) × Option j.X :=
    fun i => ((i.1, i.2.map Prod.fst), i.2.map Prod.snd)
  rw [test_eq, test_eq]
  refine P.sc_embed e ?_ ?_ ?_ ?_ ?_
  · rintro ⟨_, _ | ⟨_, _⟩⟩ ⟨_, _ | ⟨_, _⟩⟩
      <;> simp [e, prod]
    grind
  · rintro a ⟨_, _ | ⟨_, _⟩⟩ ⟨_, _ | ⟨_, _⟩⟩
      <;> simp [vw, opt_rel, opRel, e, prod, and_assoc, forall_and]
  · rintro ⟨_, _ | ⟨_, _⟩⟩ <;> simp [wgt, e, prod, add_assoc]
  · let := Fintype.ofFinite R
    let := Fintype.ofFinite D
    rintro ⟨_, _ | ⟨_, _⟩⟩
    · simp [arr, e, tensorElse, prod]
    · simp [arr, e, tensorIn, prod, finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right,
        Finset.sum_mul, mul_assoc]
  · rintro ⟨⟨_, _ | _⟩, _ | _⟩ h
    · exact ⟨(_, none), rfl⟩
    · simp [arr, tensorIn] at h
    · simp [arr, tensorElse] at h
    · exact ⟨(_, some (_, _)), rfl⟩

omit [Finite R] [Finite D] in
lemma swap (g : Gen K R) (j : Gen K D) :
    Iso (g.prod j) ((j.prod g).rows Prod.swap) (Equiv.prodComm g.X j.X) where
  rel _ _ _ := and_comm
  s _ := add_comm ..
  tensor _ _ := mul_comm ..

end Ctx

open Ctx

namespace Gets

lemma k_prodR (hg : g.In s) {j k : Gen K D} (q : Gets C r s c j k) :
    Gets C r s c (g.prod j) (g.prod k) := by
  refine ⟨hg.prod q.outIn, hg.prod q.inIn, ?_⟩
  intro P X _ V u hv hu A B t ht a
  replace hg := hg.mono ht
  rw [test_prod, test_prod]
  exact q.bound P (Ctx.sep hv hg _) (hwgt hu hg ..) _ _ ht _

lemma k_prodL (p : Gets C r s c g h) {j : Gen K D} (hj : j.In s) :
    Gets C r s c (g.prod j) (h.prod j) :=
  ((k_prodR hj p).k_rows Prod.swap).k_recog _ _ (swap ..) (swap ..)

lemma k_prod (p : Gets C r s c g h) {j k : Gen K D} (q : Gets C r s d j k) :
    Gets C r s (c + d) (g.prod j) (h.prod k) :=
  (p.k_prodL q.outIn).k_trans (k_prodR p.inIn q)

end Gets

end Gen

end OAI.NumberTheory.HeckeWeil.T

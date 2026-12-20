/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Product
public import OAI.NumberTheory.HeckeWeil.T.Score.Slot

/-!
# One-site operation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R X : Type} [Field K] [Finite R] [Finite X]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

namespace Ctx

lemma slotScore (a : Site) (w : X → ℝ) :
    (Layout.atom a X).view.Score w :=
  .site a fun _ _ e => congrArg _ (e rfl)

end Ctx

open Ctx

namespace Gets

lemma k_scale (hg : g.In s) (a : K) (hc : C.scalar a ≤ ↑c) :
    Gets C r s c (g.set (a • g.T)) g := by
  refine ⟨hg, hg, ?_⟩
  intro P Z _ V w hv hw A B t ht d
  let I := Z × Option g.X
  let f (i : I) := i.2.isSome
  let L := Layout.atom (cloud r 0) Bool
  let D (b : Bool) := if b then a else 1
  let u (b : Bool) := if b then c else 0
  let v := wgt w g (d - c)
  let F (T : I → K) (i : I × Bool) := if f i.1 = i.2 then T i.1 else 0
  have embed (T : I → K) (b : Bool → ℝ) (v' : I → ℝ) (e : ∀ i, v' i = v i + b (f i)) :
      P.score (vw r t V g) v' T =
      P.score ((vw r t V g).prod L.view) (pairScore v b) (F T) := by
    refine P.sc_embed (fun i => (i, f i)) (fun _ _ h => (Prod.mk.inj h).1) ?_
      (fun i _ => e i) (fun _ => (ite_eq_left rfl).symm) ?_
    · refine fun b i j => (and_iff_left_of_imp ?_).symm
      intro h hb
      have l := opt_rel.mp (h.2 0 hb.symm) (zero_live _)
      rcases i with ⟨_, _ | _⟩ <;> rcases j with ⟨_, _ | _⟩ <;> first | rfl | contradiction
    · rintro ⟨i, y⟩ ne
      exact ⟨i, Prod.ext rfl (by_contra fun n => ne (ite_eq_right n))⟩
  let h := g.set (a • g.T)
  change P.score (vw r t V g) v (arr A B h) ≤
    P.score (vw r t V g) (wgt w g d) (arr A B g)
  rw [embed _ 0 _ (by simp), embed _ u _ (by
    rintro ⟨_, _ | _⟩ <;> simp [v, wgt, u, f]; ring)]
  refine (P.sc_slot (Ctx.sep hv (hg.mono ht) r) (hwgt hw (hg.mono ht) r (d - c))
    (slotScore _ u) (slotScore _ 0) (IsLocal.atom _ (Matrix.diagonal D))
    (T := F (arr A B g)) ?_).trans (add_le_of_nonpos_right ?_)
  · let := Fintype.ofFinite R
    rintro ⟨i, _ | x⟩ b <;> cases b <;> rw [mv_diagonal] <;>
      simp [F, f, h, D, set, arr, finsum_eq_sum_of_fintype, Finset.mul_sum, mul_left_comm]
  · refine (C.toll_le_iff ..).mpr fun T => ?_
    rw [add_zero, Tariff.marks_eq, mv_diagonal, Tariff.marks_eq]
    refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => ?_
    rw [Pi.zero_apply, WithBot.coe_zero, add_zero, Tariff.scalar_mul, add_comm]
    exact add_le_add_right (by cases x <;> simp [D, u, hc]) _

lemma k_piece (hg : g.In s) (hh : h.In s)
    {Z : Type} (x : Z → g.X) (y : Z → h.X) (a : K)
    (rel : ∀ t i j, g.view.rel t (x i) (x j) ↔ h.view.rel t (y i) (y j))
    (cost : ∀ i, C.scalar a + ↑(g.s (x i)) ≤ ↑(h.s (y i) + c))
    (get : ∀ j i, g.T j (x i) = a * h.T j (y i))
    (cover : ∀ j i, g.T j i ≠ 0 → i ∈ Set.range x)
    (box : ∀ j i, h.T j i ≠ 0 → (∀ t, ∃ z, h.view.rel t i (y z)) → i ∈ Set.range y) :
    Gets C r s c g h := by
  cases hd : C.scalar a with
  | bot =>
      refine k_zero hg hh ?_ _
      ext j i
      by_contra n
      obtain ⟨i, rfl⟩ := cover j i n
      exact n ((get ..).trans (by rw [(C.scalar_eq_bot).mp hd, zero_mul]; rfl))
  | coe d =>
      rw [← sub_add_cancel c d]
      refine k_trans ?_ (k_scale hh a hd.le)
      refine k_piece1 hg ?_ x y rel ?_ get cover ?_
      · exact hh
      · intro j i _
        specialize cost i
        rw [hd, ← WithBot.coe_add, WithBot.coe_le_coe] at cost
        change _ ≤ h.s (y i) + _
        linarith
      · exact fun j i ne => box j i (right_ne_zero_of_mul (show a * h.T j i ≠ 0 from ne))

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T

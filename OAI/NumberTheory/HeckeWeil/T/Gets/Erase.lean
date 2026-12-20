/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Atom

/-!
# Erasing labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R}

open Ctx

namespace Gets

lemma k_erase (na : ¬ C.arch) (hg : g.In s) (hh : h.In s) (e : h.X → g.X)
    (rel : ∀ a i j, h.view.rel a i j → g.view.rel a (e i) (e j))
    (w : ∀ i, g.s (e i) = h.s i)
    (get : ∀ j, g.T j = View.push e (h.T j)) :
    Gets C r s 0 g h := by
  refine ⟨hg, hh, ?_⟩
  intro P Z _ V u hv hu A B t ht d
  let f (i : Z × Option h.X) := (i.1, i.2.map e)
  have le : (vw r t V g).comap f ≤ vw r t V h := by
    rintro a ⟨z, x⟩ ⟨q, y⟩ l
    refine ⟨l.1, fun b hb k => ?_⟩
    have r := l.2 b hb k
    cases x <;> cases y <;> first | exact r | exact rel _ _ _ r
  have eq : wgt u g d ∘ f = wgt u h d := by
    ext ⟨z, _ | i⟩ <;> simp [wgt, f, w]
  have push : arr A B g = View.push f (arr A B h) := by
    let := Fintype.ofFinite R
    let := Fintype.ofFinite Z
    let := Fintype.ofFinite h.X
    ext ⟨z, _ | i⟩
    · simp [View.push_apply, Fintype.sum_prod_type, Fintype.sum_option, f, arr]
    simp [arr, get, View.push_apply, Fintype.sum_prod_type, Fintype.sum_option,
      f, finsum_eq_sum_of_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [ite_and, Finset.sum_ite_irrel]
  rw [sub_zero, test_eq, test_eq, push, ← P.sc_comap (hwgt hu (hg.mono ht) r d), eq]
  simpa using (P.flux_ultra na le).score (hwgt hu (hh.mono ht) r d) (arr A B h)

lemma k_trim (na : ¬ C.arch) {I : Type} [Finite I] {g : I → Gen K R}
    (p : ∀ i, (g i).In s) (ht : t ⊆ s) :
    Gets C r s 0 (concat t g) (concat s g) := by
  have h := in_concat p ht
  refine k_erase na h (in_concat p le_rfl) id ?_ (fun _ => rfl)
    (fun _ => (View.push_id _).symm)
  rintro a ⟨i, x⟩ ⟨j, y⟩ r
  by_cases ha : a ∈ live s
  · have : i = j := sumView_has g (by rw [tags_eq p]; exact ha) r
    subst j
    exact (rel_sumView ..).mpr ((rel_sumView ..).mp r)
  · exact by_contra fun n => ha (h ⟨_, _, n⟩)

lemma k_merge (na : ¬ C.arch) (hg : g.In s) {I : Type} [Fintype I] (T : I → Matrix R g.X K)
    (he : g.T = ∑ i, T i) : Gets C r s 0 g (concat s fun i => g.set (T i)) := by
  let h i := g.set (T i)
  have p (i) : (h i).In s := hg
  refine k_erase na hg (in_concat p le_rfl) (fun x => x.2) ?_ (fun _ => rfl) ?_
  · rintro a ⟨i, x⟩ ⟨j, y⟩ r
    by_cases ha : a ∈ live s
    · have : i = j := sumView_has h (by rw [tags_eq p]; exact ha) r
      subst j
      exact (rel_sumView ..).mp r
    · exact by_contra fun n => ha (hg ⟨_, _, n⟩)
  · intro j
    let := Fintype.ofFinite g.X
    ext x
    simp [concat, set, View.push_apply, he, Matrix.sum_apply, Fintype.sum_sigma]

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T

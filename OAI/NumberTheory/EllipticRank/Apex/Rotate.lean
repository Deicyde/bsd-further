/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Lead
public import OAI.NumberTheory.EllipticRank.Apex.Pivot
public import OAI.NumberTheory.EllipticRank.Apex.Twist

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Finset

variable {I σ : Type} [Fintype I] [Fintype σ] {D : σ → ℕ}

namespace Reg

/-- Gives separating additive ordering weight with pure monomial first.
Use signed digits in radix D s + 1, negating the digit at the chosen copy. -/
private lemma sep (D : σ → ℕ) (o : I) (u : Finset (I × σ)) :
    ∃ w : Weight (I × σ),
      (∀ m : Reg I D, w (pure D o).expo ≤ w m.expo) ∧
      ∀ m n : Reg I D, w m.expo = w n.expo →
        ∀ k ∈ u, m.expo k = n.expo k := by
  induction u using Finset.cons_induction with
  | empty => exact ⟨0, fun _ => le_rfl, by simp⟩
  | cons k u _ ih =>
    obtain ⟨w, low, inj⟩ := ih
    rcases k with ⟨i,s⟩
    let B : ℤ := D s + 1
    have pos : 0 < B := by unfold B; omega
    have bound (m : Reg I D) : m s i ≤ D s :=
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (m s).total
    let d : Weight (I × σ) :=
      { toFun := fun a => if o = i then -(a (i,s) : ℤ) else a (i,s)
        map_zero' := by simp
        map_add' := by intros; split <;> simp [add_comm] }
    let f : Weight (I × σ) :=
      { toFun := fun a => B * w a + d a
        map_zero' := by simp
        map_add' := by intros; rw [map_add, map_add]; ring }
    refine ⟨f, fun m => add_le_add (mul_le_mul_of_nonneg_left (low m) pos.le) ?_, ?_⟩
    · by_cases e : o = i
      · subst i; simpa [d, pure, Parts.whole_self] using bound m
      · simp [d, e, pure, Parts.whole_ne e]
    intro m n h j hj
    change B * w m.expo + d m.expo = B * w n.expo + d n.expo at h
    have e : d m.expo = d n.expo := by
      apply sub_eq_zero.mp
      apply Int.eq_zero_of_abs_lt_dvd (m := B) ⟨w n.expo - w m.expo, by linear_combination h⟩
      have := bound m
      have := bound n
      simp only [d, B, AddMonoidHom.coe_mk, ZeroHom.coe_mk, expo_apply, abs_lt]
      split <;> omega
    rcases mem_cons.mp hj with rfl | mem
    · simp only [d, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e
      split at e <;> omega
    rw [e] at h
    exact inj m n (mul_left_cancel₀ pos.ne' (add_right_cancel h)) _ mem

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

/-- Tilt with a separating weight gives pivot data. -/
private def rotor (t : Tilt I) (w : Weight (I × σ))
    (inj : Function.Injective fun m : Reg I D => w m.expo) :
    Pivot.Spin (ι := Reg I D) v ℤ where
  A := Matrix.of t.entry
  B := Matrix.of t.entry
  inv := by ext m n; rw [Matrix.one_apply]; exact t.square m n
  low _ _ := (t.coeff_guard _ _).2 v hv
  blow _ _ := (t.coeff_guard _ _).2 v hv
  wt m := w m.expo
  inj := inj

/-- Lead position among register elements gives actual lead monomial
as combination only uses the given multidegree. -/
private lemma rotor_lead (t : Tilt I) (w : Weight (I × σ))
    (inj : Function.Injective fun m : Reg I D => w m.expo)
    (i : Reg I D) (x : Reg I D → K)
    (h : Pivot.Leads (rotor v hv t w inj) i x) :
    Lead w (∑ j, x j • t.act (j.mon (K := K))) i.expo := by
  let s := rotor v hv t w inj
  have coeff (k : Reg I D) :
      (∑ j, x j • t.act (j.mon (K := K))).coeff k.expo = s.A.mulVec x k := by
    rw [MvPolynomial.coeff_sum]
    exact sum_congr rfl fun j _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]; rfl
  refine ⟨(coeff i).trans h.1, ?_⟩
  intro a ne le
  by_cases ha : grade a = D
  · obtain ⟨k, rfl⟩ := range_expo ha
    exact (coeff k).trans (h.2 k (le.lt_of_ne (inj.ne (ne_of_apply_ne _ ne))))
  rw [MvPolynomial.coeff_sum]
  exact sum_eq_zero fun j _ => by
    rw [MvPolynomial.coeff_smul, Reg.mon, (t.coeff_guard _ _).1 (by simpa using Ne.symm ha),
      smul_zero]

include hv in
/-- A closed convex set of scores, stable under three operations in
combination (tilting, weighted-bounded combinations, and extracting
leading terms), supplies scores at least the average, up to a loss from multinomial
coefficients. -/
theorem rotate [Nonempty I] (u : Set (Reg I D → ℝ)) (cl : IsClosed u)
    (mid : ∀ p ∈ u, ∀ q ∈ u, (fun i => (p i + q i) / 2) ∈ u)
    (rotate_step : ∀ p ∈ u, ∀ q (t : Tilt I) (x : Reg I D → Reg I D → K)
      (w : Weight (I × σ)),
      (∀ i j, v (x i j) ≤ Real.exp (p j - q i)) →
      (∀ i, Lead w (∑ j, x i j • t.act (j.mon (K := K))) i.expo) →
      q ∈ u)
    {p} (hp : p ∈ u) {e : ℝ} (loss : ∀ m : Reg I D, Real.exp (-e) ≤ v (m.mult : K)) :
    ∃ q ∈ u, ∀ i, (∑ j, p j) / Fintype.card (Reg I D) - e ≤ q i := by
  have stable t w inj : Pivot.Stable u (rotor v hv t w inj) := by
    intro p q C step h
    exact rotate_step _ h _ t C.col w step.bound
      (fun i => rotor_lead v hv t w inj _ _ (step.leads i))
  let o : I := Classical.ofNonempty
  obtain ⟨w, lo, h⟩ := sep D o univ
  have inj : Function.Injective fun m : Reg I D => w m.expo :=
    fun _ _ e => expo_inj (Finsupp.ext fun j => h _ _ e j (mem_univ _))
  exact Pivot.two hv cl mid hp _
    (stable ⟨o,false⟩ w inj)
    (stable ⟨o,true⟩ (-w) (fun _ _ e => inj (neg_inj.mp e))) (pure D o) lo
    (Tilt.ones ⟨o,false⟩ rfl) (fun j => neg_le_neg (lo j)) e
    (fun j => (loss j).trans_eq (congrArg v (Tilt.expands ⟨o,true⟩ rfl j).symm))

end Reg
end OAI.NumberTheory.EllipticRank.Apex

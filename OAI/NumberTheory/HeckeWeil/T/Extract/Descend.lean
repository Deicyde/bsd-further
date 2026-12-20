/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Extract.Rules

/-!
# Local field extension does not lower distance to a finitely generated span
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open scoped Classical

variable {K F X I : Type} [Field K] [Field F] [Finite X]

namespace Descent

-- Remove a column by residual projection.
theorem ultra (e : K →+* F) (C : Tariff F) (hc : ¬C.arch)
    (a : I → F) (s : Finset I) (T : X → K) (U : I → X → K) :
    ∃ b : I → K,
      C.mass (e ∘ T - ∑ i ∈ s, e (b i) • (e ∘ U i)) ≤
      C.mass (e ∘ T - ∑ i ∈ s, a i • (e ∘ U i)) := by
  let := Fintype.ofFinite X
  induction s using Finset.induction_on generalizing T U with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    let V := e ∘ U j
    by_cases hv : V = 0
    · simp only [show e ∘ U j = 0 from hv, smul_zero, zero_add]
      exact ih T U
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    obtain ⟨y, -, hy⟩ := Finset.univ.exists_max_image (fun x => C.abv (V x))
      ⟨x, Finset.mem_univ x⟩
    have pos : 0 < C.abv (V y) := (C.abv.pos hx).trans_le (hy x (Finset.mem_univ x))
    have nz : V y ≠ 0 := mt (C.abv.eq_zero.mpr) pos.ne'
    let red (R : X → K) := R - (R y / U j y) • U j
    let k (R : X → K) := R y / U j y
    let rhs (c : I → F) := e ∘ T - ∑ i ∈ s, c i • (e ∘ U i)
    have eqn (c : I → F) :
        e ∘ red T - ∑ i ∈ s, c i • (e ∘ red (U i)) =
        rhs c - (e (k T) - ∑ i ∈ s, c i * e (k (U i))) • V := by
      have r (R : X → K) : e ∘ red R = e ∘ R - e (k R) • V := by
        ext; simp [red, V, k]
      simp_rw [r, smul_sub, Finset.sum_sub_distrib, sub_smul, Finset.sum_smul, mul_smul]
      unfold rhs
      abel
    obtain ⟨b, hb⟩ := ih (red T) (fun i => red (U i))
    change C.mass (e ∘ red T - ∑ i ∈ s, (e ∘ b) i • (e ∘ red (U i))) ≤ _ at hb
    rw [eqn (e ∘ b), eqn a] at hb
    let d := k T - ∑ i ∈ s, b i * k (U i)
    refine ⟨Function.update b j d, ?_⟩
    rw [Function.update_self, Finset.sum_congr (g := fun i => e (b i) • (e ∘ U i)) rfl
      (fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]),
      add_comm, ← sub_sub, show e d = e (k T) - ∑ i ∈ s, (e ∘ b) i * e (k (U i)) by simp [d]]
    apply hb.trans
    rw [add_comm (a j • _), ← sub_sub]
    let D := rhs a - a j • V
    have g : e (k T) - ∑ i ∈ s, a i * e (k (U i)) = D y / V y + a j := by
      simp only [k, D, rhs, map_div₀, ← mul_div_assoc, ← Finset.sum_div,
        Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, sub_div, mul_div_cancel_right₀ _ nz, sub_add_cancel]
      rfl
    rw [g, add_smul, add_comm (_ • V), ← sub_sub]
    change C.mass (D - (D y / V y) • V) ≤ C.mass D
    rw [Tariff.mass_eq, C.c_nonarch hc, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    refine Finset.sup_le fun i _ => ?_
    change C.scalar (D i - D y / V y * V i) ≤ C.mass D
    rw [Tariff.mass, sub_eq_add_neg]
    refine C.charge_mono (C.abv.nonneg _) ((C.ultra hc _ _).trans (max_le (C.le_F D i) ?_))
    rw [C.abv.map_neg, map_mul, map_div₀]
    refine le_trans (mul_le_mul_of_nonneg_left (hy i (Finset.mem_univ i))
      (div_nonneg (C.abv.nonneg _) pos.le)) ?_
    rw [div_mul_cancel₀ _ pos.ne']
    exact C.le_F D y

end Descent

end OAI.NumberTheory.HeckeWeil.T

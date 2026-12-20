/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Thin.Lift
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Lap

variable (S : Set Nat.Primes)

/-- Full score kernel. `z` is storage-squared, `c` rank correction,
`J` prime kernel. -/
def profile (X z c : ℝ) (J : ℝ → ℝ) (d : ℝ) : ℝ :=
  (z * Z S d + (c-X⁻¹)) + J d

lemma cont_profile {J : ℝ → ℝ} (h : Continuous J) (X z c : ℝ) :
    Continuous (profile S X z c J) :=
  (((continuous_Z _).const_mul _).add_const _).add h

variable {S}

private lemma sampling_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {f : ℝ → ℝ}, Continuous f →
      (∀ x, 0 ≤ x → |f x| ≤ X^12) → SepBound (X^90) (X^24) f →
      ∫ x, f x ∂expo (X^89) ≤ ε := by
  have decay : Tendsto (fun X : ℝ => X⁻¹ + 3*(X^37 * exp (-X)) + 437400 / X^2)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add,div_eq_mul_inv,Function.comp_apply] using
      (tendsto_inv_atTop_zero.add ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 37).const_mul 3)).add
        ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul 437400)
  filter_upwards [eventually_ge_atTop 1,decay.eventually (ge_mem_nhds he)]
    with X hX hx f hf hb h
  let n := ⌈X^25⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have lo : X^25 ≤ n := Nat.le_ceil _
  have hi : (n:ℝ)+1 ≤ 3*X^25 := by
    unfold n
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X^25 by positivity),one_le_pow₀ (n:=25) hX]
  refine (Thin.sample (M := X^12) (D := X^24) (U := X^90) (by positivity : 0 < X^89) (by positivity) (by positivity)
    (by positivity) hf hb h n hn).trans ?_
  rw [show -(X^89)⁻¹ * X^90 = -X by field_simp]
  calc
    _ ≤ X^24/X^25 + X^12 * (3*X^25 * exp (-X) + (3*X^25)^3 * 81 * (200/X^89)) := by
      gcongr
    _ = X⁻¹ + 3*(X^37 * exp (-X)) + 437400 / X^2 := by field_simp; ring
    _ ≤ _ := hx

lemma scalar_score (hf : KernelFacts S) {J : ℝ → ℝ} (hj : Continuous J)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ x, 0 ≤ x → |J x| ≤ C)
    (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {z : ℝ}, |z| ≤ X^11 →
      SepBound (X^90) (X^24) (profile S X z c J) →
      c + (X^89)⁻¹ * lap J (X^89)⁻¹ ≤ 3*ε := by
  obtain ⟨C,hC,hZ⟩ := hf.bound_Z
  obtain ⟨B,hB,hJ⟩ := hb
  obtain ⟨M,hM,hl⟩ := hf.lap_Z
  have htend : Tendsto (fun X : ℝ => (X^89)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by decide))
  filter_upwards [htend.eventually hl, eventually_ge_atTop 1, eventually_ge_atTop (C+|c|+1+B),
    eventually_ge_atTop ε⁻¹, eventually_ge_atTop (M/ε), sampling_error he]
    with X hl hX hc hi hM' hs z hz h
  have hx := zero_lt_one.trans_le hX
  have ht : 0 < X^89 := by positivity
  have := prob ht
  have hp (d) (hd : 0 ≤ d) : |profile S X z c J d| ≤ X^12 := by
    refine le_trans (b := X^11*C + (|c|+1) + B) ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add ?_ ?_)) (hJ d hd))) ?_
    · rw [abs_mul]
      exact mul_le_mul hz (hZ d hd) (abs_nonneg _) (by positivity)
    · exact (abs_sub ..).trans (add_le_add le_rfl (by
        rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hX))
    · rw [show X^12 = X^11 * X by ring]
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ X^11 by positivity),
        le_mul_of_one_le_left (show 0 ≤ |c|+1+B by positivity) (one_le_pow₀ (n:=11) hX)]
  specialize hs (cont_profile S hj X z c) hp h
  have zi : Integrable (Z S) (expo (X^89)) :=
    (integrable_const C).mono' (continuous_Z S).aestronglyMeasurable
      ((ae_expo _).mono fun x hx => hZ x hx.le)
  have ji : Integrable J (expo (X^89)) :=
    (integrable_const B).mono' hj.aestronglyMeasurable
      ((ae_expo _).mono fun x hx => hJ x hx.le)
  have gi : Integrable (fun x => z * Z S x + (c-X⁻¹)) (expo (X^89)) :=
    (zi.const_mul z).add (integrable_const _)
  unfold profile at hs
  rw [integral_add gi ji,
    integral_add (zi.const_mul z) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, int_expo ht, int_expo ht] at hs
  have hz' : |z * ((X^89)⁻¹ * lap (Z S) (X^89)⁻¹)| ≤ ε := calc
    _ ≤ X^88 * ((X^89)⁻¹*M) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
      exact mul_le_mul (hz.trans (pow_le_pow_right₀ hX (by decide)))
        (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity) (by positivity)
    _ = M/X := by field_simp
    _ ≤ ε := (div_le_iff₀ hx).mpr (by rw [mul_comm]; exact (div_le_iff₀ he).mp hM')
  have hi' : X⁻¹ ≤ ε := by simpa using one_div_le_one_div_of_le (inv_pos.mpr he) hi
  linarith only [hs,(abs_le.mp hz').1,hi']

end Lap
end OAI.NumberTheory.RankCircuits.Window

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Integral
public import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open ProbabilityTheory


abbrev gauss : Measure ℝ := gaussianReal 0 2

lemma gauss_neg : MeasurePreserving (fun x => -x) gauss gauss :=
  ⟨by fun_prop, by rw [gauss, gaussianReal_map_neg, neg_zero]⟩

lemma gauss_mean : ∫ x, x ∂gauss = 0 :=
  integral_id_gaussianReal

lemma gauss_sq : ∫ x, x^2 ∂gauss = 2 := by
  rw [← variance_of_integral_eq_zero (by fun_prop) gauss_mean,
    gauss, variance_fun_id_gaussianReal]
  norm_num

lemma gauss_intable_sq : Integrable (fun x => x^2) gauss := by
  by_contra h
  have := gauss_sq
  rw [integral_undef h] at this
  norm_num at this

lemma gauss_intable : Integrable (fun x => x) gauss :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

lemma gauss_abs : ∫ x, |x| ∂gauss ≤ 2 := calc
  _ ≤ ∫ x, 1 + x^2/2 ∂gauss :=
    integral_mono gauss_intable.abs ((integrable_const _).add (gauss_intable_sq.div_const _))
      (fun x => abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)], by nlinarith [sq_nonneg (x-1)]⟩)
  _ ≤ 2 := by
    rw [integral_add (integrable_const _) (gauss_intable_sq.div_const _),
      integral_div, gauss_sq]
    norm_num

end OAI.NumberTheory.RankCircuits.Window

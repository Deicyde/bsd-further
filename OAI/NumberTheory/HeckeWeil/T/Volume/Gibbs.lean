/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.Calculus.DSlope
public import OAI.NumberTheory.HeckeWeil.T.Volume.Law

/-!
# Soft expansion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter Topology

namespace Gibbs

variable {I : Type} [Fintype I] {w : ℝ}

variable [Nonempty I]

def mix (w : ℝ) (x : I → ℝ) :=
  w * (Real.log (∑ i, Real.exp (x i / w)) - Real.log (Nat.card I))

/-- The continuous divided difference handles terms equal to their limit. -/
private lemma scaled {f w x : ℝ → ℝ} {a b d : ℝ} (hf : HasDerivAt f d a)
    (hw : Tendsto w atTop atTop)
    (hx : Tendsto (fun J => w J * (x J - a)) atTop (𝓝 b)) :
    Tendsto (fun J => w J * (f (x J) - f a)) atTop (𝓝 (b * d)) := by
  have ha : Tendsto x atTop (𝓝 a) := by
    have H := (hx.div_atTop hw).add_const a
    rw [zero_add] at H
    refine H.congr' ?_
    filter_upwards [hw.eventually (eventually_gt_atTop 0)] with J hJ
    rw [mul_div_cancel_left₀ _ hJ.ne', sub_add_cancel]
  have H := hx.mul ((continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp ha)
  rw [dslope_same, hf.deriv] at H
  refine H.congr fun J => ?_
  rw [Function.comp_apply, mul_assoc]
  exact congrArg (w J * ·) (sub_smul_dslope f a (x J))

lemma expansion {w : ℝ → ℝ} (hw : Tendsto w atTop atTop)
    {x : ℝ → I → ℝ} {y : I → ℝ} (hx : ∀ i, Tendsto (fun J => x J i) atTop (𝓝 (y i))) :
    Tendsto (fun J => mix (w J) (x J)) atTop (𝓝 ((∑ i, y i) / Nat.card I)) := by
  rw [div_eq_mul_inv]
  refine scaled (Real.hasDerivAt_log (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hw ?_
  have hi (i : I) : Tendsto (fun J => w J * (Real.exp (x J i / w J) - Real.exp 0))
      atTop (𝓝 (y i * Real.exp 0)) := by
    refine scaled (Real.hasDerivAt_exp 0) hw ?_
    refine (hx i).congr' ?_
    filter_upwards [hw.eventually (eventually_gt_atTop 0)] with J hJ
    rw [sub_zero, mul_div_cancel₀ _ hJ.ne']
  simpa only [Real.exp_zero, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    using tendsto_finsetSum Finset.univ (fun i _ => hi i)

lemma soft_uniform (hw : 0 < w) (x : I → ℝ) :
    soft w (fun i => ↑(x i)) = ↑(mix w x + w * Real.log (Nat.card I)) := by
  rw [mix, mul_sub, sub_add_cancel, OAI.NumberTheory.ExtendedRiemannHypothesis.soft,
    ite_eq_right hw.ne']
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
    OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, div_eq_inv_mul]
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.logBot, ite_eq_right (by positivity),
    OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]

end Gibbs

end OAI.NumberTheory.HeckeWeil.T

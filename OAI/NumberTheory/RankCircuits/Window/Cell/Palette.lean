/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Integral
public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real


abbrev Style := ℝ

namespace Palette

open Set

def wrap := toIocMod width_pos 0

lemma wrap_mem (x : ℝ) : wrap x ∈ Ioc 0 width := by
  simpa [wrap] using toIocMod_mem_Ioc width_pos 0 x

lemma wrap_self {x : ℝ} (h : x ∈ Ioc 0 width) : wrap x = x :=
  (toIocMod_eq_self _).mpr (by simpa)

lemma wrap_wrap (x : ℝ) : wrap (wrap x) = wrap x := wrap_self (wrap_mem x)

@[fun_prop] lemma measurable_wrap : Measurable wrap := by
  unfold wrap
  simp_rw [show toIocMod width_pos 0 = (fun x => _) from
    funext (toIocMod_eq_sub_fract_mul width_pos 0)]
  fun_prop

def law : Measure ℝ :=
  (ENNReal.ofReal width)⁻¹ • volume.restrict (Ioc 0 width)

instance : IsProbabilityMeasure law := by
  constructor
  simp [law]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr width_pos).ne'
    ENNReal.ofReal_ne_top

lemma int_law (f : ℝ → ℝ) :
    ∫ x, f x ∂law = width⁻¹ * ∫ x in (0:ℝ)..width, f x := by
  rw [law, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal width_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le width_pos.le]

lemma int_rotate (t : ℝ) (f : ℝ → ℝ) :
    ∫ x, f (wrap (t+x)) ∂law = ∫ x, f x ∂law := by
  have hp : Function.Periodic (fun x => f (wrap x)) width :=
    fun x => congrArg f (toIocMod_periodic width_pos 0 x)
  rw [int_law, int_law, intervalIntegral.integral_comp_add_left (fun x => f (wrap x)),
    add_zero, hp.intervalIntegral_add_eq _ 0, zero_add,
    intervalIntegral.integral_of_le width_pos.le,
    intervalIntegral.integral_of_le width_pos.le]
  exact congrArg (_ * ·) (setIntegral_congr_fun measurableSet_Ioc
    (fun _ hx => congrArg f (wrap_self hx)))

/-- The style at relative coordinate t. -/
def atStyle (t : ℝ) (a : Style) : Style := wrap (t+a)

@[fun_prop] lemma meas_atStyle : Measurable (Function.uncurry atStyle) := by
  unfold Function.uncurry atStyle; fun_prop

lemma at_mp (t : ℝ) : MeasurePreserving (atStyle t) law law := by
  change MeasurePreserving (fun x => wrap (t+x)) law law
  have hm : Measurable (fun x => wrap (t+x)) := by fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hs,
    ← integral_indicator_one hs, integral_map hm.aemeasurable, int_rotate]
  exact aestronglyMeasurable_const.indicator hs

def z (x : ℝ) : ℝ := exp (wrap x / 2)
def C (X : ℝ) (a : Style) : ℝ := z a * (2*X^4)
def norm : ℝ := ∫ x, exp (-wrap x) ∂law
def f (x : ℝ) : ℝ := exp (-wrap x) / norm

@[fun_prop] lemma meas_z : Measurable z := by unfold z; fun_prop
@[fun_prop] lemma meas_C (X : ℝ) : Measurable (C X) := by unfold C; fun_prop
@[fun_prop] lemma meas_f : Measurable f := by unfold f; fun_prop

lemma z_lower (x : ℝ) : 1 ≤ z x := one_le_exp (half_pos (wrap_mem x).1).le

lemma z_upper (x : ℝ) : z x ≤ 1 + width := by
  unfold z
  apply le_trans (b := exp (width / 2))
  · gcongr; exact (wrap_mem x).2
  have hp := width_pos
  have hu := width_lt_half
  apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma z_le (x : ℝ) : z x ≤ 2 :=
  (z_upper _).trans (by linarith [width_lt_half])

lemma C_nonneg (X : ℝ) (a : Style) : 0 ≤ C X a :=
  mul_nonneg (zero_le_one.trans (z_lower _)) (by positivity)

lemma C_le (X : ℝ) (a : Style) : C X a ≤ 2*(2*X^4) :=
  mul_le_mul_of_nonneg_right (z_le _) (by positivity)

lemma expWrap_le (x : ℝ) : exp (-wrap x) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (wrap_mem _).1.le)

lemma norm_ge : 1/2 ≤ norm := calc
  _ = ∫ _x, (1/2:ℝ) ∂law := by simp
  _ ≤ _ := by
    unfold norm
    refine integral_mono (integrable_const _) (intable_c (by fun_prop) 1
      (fun x => by rw [abs_of_pos (exp_pos _)]; exact expWrap_le x)) ?_
    intro x
    linarith [add_one_le_exp (-wrap x), (wrap_mem x).2, width_lt_half]

lemma norm_pos : 0 < norm := (by norm_num : (0:ℝ) < 1/2).trans_le norm_ge

lemma f_pos (x : ℝ) : 0 < f x := div_pos (exp_pos _) norm_pos

lemma f_le (x : ℝ) : f x ≤ 2 :=
  (div_le_iff₀ norm_pos).mpr (by linarith [expWrap_le x, norm_ge])

lemma int_f : ∫ x, f x ∂law = 1 := by
  unfold f
  rw [integral_div]
  exact div_self norm_pos.ne'

lemma intable_f : Integrable f law :=
  intable_c (by fun_prop) 2 (fun x => by rw [abs_of_pos (f_pos _)]; exact f_le x)

end Palette

end OAI.NumberTheory.RankCircuits.Window

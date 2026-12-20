/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Tests
public import OAI.NumberTheory.RankCircuits.Window.Heat.Mixed

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real


lemma bank_nonneg (X : ℝ) : 0 ≤ bank X := by unfold bank; positivity

lemma jitter_pos (X : ℝ) : 0 < jitter X := by unfold jitter; positivity

lemma jitWeight_nonneg (X : ℝ) : 0 ≤ jitWeight X := by unfold jitWeight; positivity

namespace Palette

variable (X : ℝ)

abbrev two := law.prod law

lemma swap : MeasurePreserving Prod.swap two two := ⟨by fun_prop, Measure.prod_swap⟩

@[fun_prop] lemma meas_b : Measurable (b X) := by unfold b; fun_prop
@[fun_prop] lemma meas_fb : Measurable (fb X) := by unfold fb; fun_prop
@[fun_prop] lemma meas_ff : Measurable ff := by unfold ff; fun_prop

lemma ff_pos (a : Two) : 0 < ff a := mul_pos (f_pos _) (f_pos _)
lemma ff_int : Integrable ff two :=
  intable_f.mul_prod intable_f

lemma ff_le (a : Two) : ff a ≤ 2*2 :=
  mul_le_mul (f_le _) (f_le _) (f_pos _).le (by norm_num)

lemma int_ff : ∫ a, ff a ∂two = 1 := by
  unfold ff
  rw [integral_prod_mul f f, int_f, one_mul]

lemma abs_weighted {F : Two → ℝ} {B : ℝ} (h : ∀ a, |F a| ≤ B) :
    |∫ a, ff a * F a ∂two| ≤ B := by
  apply abs_int_bound (fun a => ff a * B) (ff_int.mul_const B)
  · intro a
    rw [abs_mul, abs_of_pos (ff_pos _)]
    exact mul_le_mul_of_nonneg_left (h a) (ff_pos _).le
  · rw [integral_mul_const, int_ff, one_mul]

lemma intable_weighted {F : Two → ℝ} (hm : Measurable F) {B : ℝ} (h : ∀ a, |F a| ≤ B) :
    Integrable (fun a => ff a * F a) two := by
  apply intable_of_bound _ (ff_int.mul_const B)
    (meas_ff.mul hm).aestronglyMeasurable
  intro a
  rw [Pi.mul_apply, abs_mul, abs_of_pos (ff_pos _)]
  exact mul_le_mul_of_nonneg_left (h _) (ff_pos _).le

lemma b_nonneg (a : Style) : 0 ≤ b X a :=
  mul_nonneg (bank_nonneg _) (zero_le_one.trans (z_lower _))

lemma abs_b (a : Style) : |b X a| ≤ bank X * 2 := by
  rw [abs_of_nonneg (b_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (z_le _) (bank_nonneg _)

lemma abs_fb (a : Style) : |fb X a| ≤ 2 * (bank X * 2) := by
  rw [fb, abs_mul, abs_of_pos (f_pos _)]
  exact mul_le_mul (f_le _) (abs_b _ _) (abs_nonneg _) (by norm_num)

lemma fb_int : Integrable (fb X) law :=
  intable_c (meas_fb X).aestronglyMeasurable _ (abs_fb X)

def bankAvg := ∫ a, fb X a ∂law
def zCoeff := bankAvg X ^ 2

lemma zCoeff_le : |zCoeff X| ≤ (2 * (bank X * 2))^2 := by
  rw [zCoeff, abs_pow]
  gcongr
  exact abs_int_le (abs_fb X)

def covAvg (φ t : ℝ) :=
  ∫ a, ff a * clipCov φ (C X a.1 / t) (C X a.2 / t) ∂two

lemma intable_cov (φ t : ℝ) :
    Integrable (fun a => ff a * clipCov φ (C X a.1 / t) (C X a.2 / t)) two :=
  intable_weighted (by fun_prop) (fun _ => clipCov_le ..)

variable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)

def mixedAvg (t d : ℝ) :=
  kernel S (fun q => covAvg X (ppAngle θ q) t) d

lemma mixedAvg_int (t d : ℝ) :
    mixedAvg X S θ t d =
      ∫ a, ff a * mixed S θ d (C X a.1 / t) (C X a.2 / t) ∂two := by
  rw [mixedAvg]
  unfold covAvg
  rw [← int_kernel S (f := fun a q => ff a *
    clipCov (ppAngle θ q) (C X a.1 / t) (C X a.2 / t)) (fun q => intable_cov X _ _)]
  apply integral_congr_ae
  exact .of_forall fun a => by
    dsimp only
    rw [mul_comm (ff a) (mixed ..), mixed, kernel_mul]
    simp_rw [mul_comm (ff a)]

lemma mixedAvg_bound (t : ℝ) {d B : ℝ} (h : MixedBound S θ d B) :
    |mixedAvg X S θ t d| ≤ B := by
  rw [mixedAvg_int]
  exact abs_weighted fun _ => h.2 ..

def scalar (d : ℝ) :=
  zCoeff X * Z S d + jitWeight X * mixedAvg X S θ (jitter X) d

def angular (d : ℝ) :=
  mixedAvg X S θ 1 d

def cellAvg (i d : ℝ) :=
  scalar X S θ d + i * angular X S θ d

def echoAvg (ζ g i d : ℝ) :=
  cellAvg X S θ i d + exp (-g/2) * (
    cellAvg X S θ (ζ*i) (g+d) +
    cellAvg X S θ (ζ*i) (g-d))

end Palette

end OAI.NumberTheory.RankCircuits.Window

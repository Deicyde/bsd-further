/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Trim
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Recovery losses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


def burden (b : Band) (M r s : ℝ) :=
  s * (M * b.a + b.b) + r

def loss (b : Band) (M r s : ℝ) :=
  2*s * Real.log (burden b M r s / (s * (b.a+b.b)))

variable {M r s : ℝ} (b : Band)

lemma burden_pos (h : 0 ≤ M) (hr : 0 ≤ r) (hs : 0 < s) :
    0 < burden b M r s :=
  add_pos_of_pos_of_nonneg (mul_pos hs
    (add_pos_of_nonneg_of_pos (mul_nonneg h b.pos.le) b.pos')) hr

@[simp] lemma loss_zero : loss b M r 0 = 0 := by simp [loss]

lemma loss_unit : loss b M 0 s =
    2*s * Real.log ((M*b.a+b.b)/(b.a+b.b)) := by
  by_cases hs : s = 0
  · simp [hs]
  rw [loss,burden,add_zero,mul_div_mul_left _ _ hs]


lemma loss_id (h : 0 ≤ M) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    2*s * Real.log (reach b) - 2*s * Real.log (2*s / burden b M r s)
      = loss b M r s := by
  rcases hs.eq_or_lt with e|e
  · simp [← e]
  rw [← mul_sub,← Real.log_div (reach_pos b).ne' (div_pos (mul_pos zero_lt_two e)
      (burden_pos b h hr e)).ne',reach,loss]
  congr 2
  field_simp

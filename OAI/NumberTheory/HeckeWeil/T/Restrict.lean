/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Generator
import OAI.NumberTheory.HeckeWeil.T.Core.Local

/-!
# Cold pricing over a subfield

Restriction transports even scored prices.
-/

public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

namespace Price

variable {F : Type} [Field F]
variable (P : Price E (Tariff.cold F)) (f : K →+* F)

/-- Restriction to a subfield. -/
def restrict : Price E (Tariff.cold K) where
  val L T := P.val L (f ∘ T)
  val_eq_bot := by intros; simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by rw [← P.val_tmul]; congr 1; ext; simp
  val_smul L a T := by
    by_cases ha : a = 0
    · subst a; simp [P.val_eq_bot]
    rw [show f ∘ (a • T) = f a • (f ∘ T) by ext; simp]
    rw [P.val_smul, Tariff.cold_scalar ha, Tariff.cold_scalar (by simpa)]
  val_mv := by
    intro X Y _ _ L M A h T
    by_cases z : A = 0
    · have : f ∘ mv A T = 0 := by ext; simp [z]
      rw [P.val_eq_bot.mpr this]; exact bot_le
    let := Fintype.ofFinite X
    rw [show f ∘ mv A T = mv (A.map f) (f ∘ T) by ext; simp [mv_apply]]
    refine (P.val_mv (h.hom f) _).trans (add_le_add le_rfl ?_)
    rw [← Tariff.feeOp, ← Tariff.feeOp, Tariff.cold_feeOp z]
    exact Tariff.cold_feeOp_nonpos _
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show f ∘ (∑ i, T i) = ∑ i, f ∘ T i by ext; simp]
    exact P.direct hs hL (fun a ha i j x y r hx hy =>
      hT a ha i j x y r (by simpa using hx) (by simpa using hy))
  move L a b T := P.move L a b _

end Price

end OAI.NumberTheory.HeckeWeil.T

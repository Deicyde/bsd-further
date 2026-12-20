/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Measured
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-! # Lengths for actions -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Action

variable {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor] [N.Rectangle]
    [R.Length] [N.Length] [N.ProductLength]
    (a : R.Action N) [a.forget.LengthPreserving]

theorem rk_star (X : R.Ob) (Y : N.Ob) :
    (X ⋆[a] Y).rk = X.rk * Y.rk := by
  rwₒ [← a.forget.rk_ob, ob_star, Ob.rk_mul, Map.rk_ob]

variable [N.PureRects]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Action

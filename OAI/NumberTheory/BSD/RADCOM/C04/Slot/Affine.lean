/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs

/-! # Slope of slot degrees -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

class SlotAffine : Prop where
  slope {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.SharpRF P)
      (B : Box) (u v : ℝ) :
    W.d (F.S B v) - W.d (F.S B u) = F.ρ * B.vol * (v - u)

end OAI.NumberTheory.BSD.RADCOM

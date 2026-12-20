/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.MarksRoll

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX DeskTheory

namespace Boat
open Params
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

lemma Model.tighten (h : Model X K L) (m : z.sea ≤ M) (sum : K ⊔ M = L)
    (cov : M ≤ (K ⊓ M) ⊔ z.earth) (num : X.num ≤ z.hot M) : Model X (K ⊓ M) M := by
  have f : Fits X (K ⊓ M) M :=
    { hp := h.hp
      low := le_inf h.low m
      le := inf_le_right
      cover := cov
      num := num
      den := by rw [z.hot_inf h.hp h.low m, inf_comm (z.hot K),← inf_assoc,
        inf_of_le_left num,h.den] }
  apply f.model
  rw [z.vol_inf,← z.vol_sup,sum]
  rtrop only [h.size]

/-- Bootstrap tighter roll markers in a possibly non-full model. -/
lemma Fits.roll_mark (h : Fits X K L) {d : z.Pulse p} {t}
    (e : z.Plays d t) (k : K ≤ N) (s : (z.time d).Sends L N)
    (wide : Marks X (X.obj.rollIm t) M) (l : N ≤ M) :
    Marks X (X.obj.rollIm t) N := by
  have m := h.marks k
  rw [le_antisymm (h.rollIm_le e m (h.low.trans k) s) (m.le wide l)]
  exact m

end Boat
end OAI.NumberTheory.RankCircuits.Square

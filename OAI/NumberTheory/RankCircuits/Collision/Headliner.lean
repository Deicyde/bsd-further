/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.BroadcastTower
public import OAI.NumberTheory.RankCircuits.Collision.AllPay
public import OAI.NumberTheory.RankCircuits.Collision.Royalties

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

open Pas

variable {m : ℤ} {t : Slot} (B : Pickup S m t c)
variable (P Q : Phrase)

/-- Raw polar heard over side inputs. -/
def royalty (e : s.RadSub (P.q.slot ε)) (d : t.RadSub (Q.q.slot ε)) : z.main.G.R :=
  SQ.Eng.Board.polar (z.main.G.res (ε*std P.D)) (z.main.G.res (ε*std Q.D))
    ((A.broadcast (R.piece e)).map (F.lamp _ y₀)).unitPt
    ((B.broadcast (R.piece d)).map (F.lamp _ y₀)).unitPt
    ((A.broadcast (R.piece e)).map (F.ideal P.d P.q P.j ε)).unitPt
    ((B.broadcast (R.piece d)).map (F.ideal Q.d Q.q Q.j ε)).unitPt / (z.main.G.res ε)^2

variable [SQ.Passage] {P Q}
variable (e : s.RadSub (P.q.slot ε)) (d : t.RadSub (Q.q.slot ε))
include e d

lemma ticket :
    A.stereo B P Q (iid lane) (iid lane) ≤ₐ[2] A.royalty B P Q e d :=
  Zoom.price (A.radio_y e) ((B.radio_y d).approx (B.unison A))
    (A.radio_vote e) (B.radio_vote d) (A.audible_out ..)
    ((B.audible_out _ _).trans (B.unison A).audible) _ _

lemma sponsor {b : Board lane V}
    (low : A.Console b) (high : B.Console b)
    (cross : 0 ≤ A.slope.flag.npair B.slope.flag)
    (zero : A.lag = 0) (zero' : B.lag = 0)
    {x y} (p : Pitch s.a x) (q : Pitch t.a y) :
    ∃ W : lane → z.main.G.R, Legal W ∧
      (∀ i, z.main.G.ofReal (P.D * Q.D + ∫ v,
        P.tone i x (axis (r.θ z) n v) * Q.tone i y (axis (r.θ z) m v) ∂S.vane.μ)
        ≤ₐ[2] W i) ∧
      rexpect (HDist.unif lane) W ≤ₐ[2] A.royalty B P Q e d :=
  ⟨fun i => A.stereo B P Q (iconst _ i) (iconst _ i),
    by legal, fun i => A.price B P Q p q cross zero zero' i i,
    (A.folded B P Q low high).symm.le.trans (A.ticket B e d)⟩

end Pickup
end OAI.NumberTheory.RankCircuits.Collision

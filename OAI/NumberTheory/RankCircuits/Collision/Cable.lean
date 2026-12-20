/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Booth
public import OAI.NumberTheory.RankCircuits.Collision.Pickup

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

lemma reliable {X Y} (h : Unison X Y) :
    Unison (A.read.map X) (A.read.map Y) := by
  have t := (S.ink_ok A.tag A.thick).nd X Y
  rw [A.read_eq,A.read_eq]
  change Unison (A.passes.epi.cutMap.map _) (A.passes.epi.cutMap.map _)
  trop only [h,t,(push_gentle A.passes.epi A.volume).dist
    ((S.barInk s A.h).map X) ((S.barInk s A.h).map Y)]

lemma listen {X Y} (h : R.zoom.Plays 1 X Y) :
    R.zoom.Plays 1 (A.read.map X) (A.read.map Y) := by
  rw [R.zoom.plays_iff, Iso.move_one] at h ⊢
  rw [← CutMap.map_scale]
  exact A.reliable h

variable {P : Phrase} (e : s.RadSub (P.q.slot ε))

include e in
lemma listen_y :
    R.zoom.Plays 1 (A.read.map ((R.side P).base s)) A.head :=
  A.listen (R.plays_head A.sector e)

include e in
lemma listen_vote [SQ.Passage] :
    R.zoom.Plays 1 (A.read.map ((R.side P).vote s)) (A.output P (iid lane)) :=
  A.listen (R.plays_input A.sector e)

end Pickup
end OAI.NumberTheory.RankCircuits.Collision

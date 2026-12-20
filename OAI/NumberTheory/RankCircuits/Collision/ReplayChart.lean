/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Headliner
public import OAI.NumberTheory.RankCircuits.Collision.Ticketed
public import OAI.NumberTheory.RankCircuits.Collision.PatchKit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

namespace Compass
variable (C : Chart R.dial)

lemma low_pitch {a} (h : C.Hit a) {x} (p : HasSt (C.lo a) x) :
    Pitch (C.lowSlot ε a).a x := by
  rw [Slot.a,C.lowSlot_I h,Chart.low,fence.a C.mesh.short.1]
  exact ((near_real.mpr p).map Real.continuous_exp.continuousAt).almost

lemma high_pitch {a} (h : C.Hit a) {x} (p : HasSt (C.hi a) x) :
    Pitch (C.highSlot ε a).a x := by
  rw [Slot.a,C.highSlot_I h,Chart.high,fence.a C.mesh.short.1]
  exact ((near_real.mpr p).map Real.continuous_exp.continuousAt).almost


lemma ticketed [SQ.Passage] (u : Por.Span F ξ ε) (hp : C.p.1 ∈ airspace z)
    (d : Recipe) (j : d.Run) :
    R.Ticketed C d j hp := by
  intro a n hit rise px py
  have S : Session R (C.grove a) := ⟨hp,R.grove_well C a⟩
  obtain ⟨hs,ht⟩ := C.tags R.tangent.1 hit n rise
  have ij := C.step n
  have l := S.patch_lo u hs ht ij
  have h := S.patch_hi u hs ht ij
  let P : Phrase := ⟨d,C.q,j⟩
  let Q : Phrase := ⟨d,C.r,j⟩
  obtain ⟨W,lg,floor,mean⟩ := (S.lo hs ht ij).sponsor (S.hi hs ht ij)
    (P:=P) (Q:=Q) (C.low_sub hit) (C.high_sub hit)
    l.console h.console (S.lensCross hs ht ij)
    rfl rfl (R.low_pitch C hit px) (R.high_pitch C hit py)
  exact ⟨W,lg,floor,mean⟩

end Compass
end OAI.NumberTheory.RankCircuits.Collision

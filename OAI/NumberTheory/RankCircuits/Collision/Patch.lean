/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Taxi
public import OAI.NumberTheory.RankCircuits.Collision.Console
public import OAI.NumberTheory.RankCircuits.Collision.Cable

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

lemma read_leak (U T) :
    (A.read U).leak (A.read T) ≤ z.main.G.res A.h * U.leak T := by
  have h (X) : A.read X = A.drop.image (S.barInk s A.h X) := by
    rw [A.read_cut, ← A.drop_spec, Hom.image_comp]; rfl
  rw [h,h]
  exact (Hom.leak_image_le ..).trans ((S.ink_hom _ A.thick).leak ..)

lemma hears_of_image {f : (z.main.X s).End} {g : V.End}
    (p : ∀ U, g.image (A.read U) ≤ A.read (f.image U))
    {X Y} (h : Hears gS X f Y) :
    Hears gS (A.read.map X) g (A.read.map Y) := by
  have t : (A.read.map X).leak g (A.read.map Y) ≤ z.main.G.res A.h * X.leak f Y := by
    layer x
    rw [CutMap.cut_map,CutMap.cut_map]
    exact (Sub.leak_mono_left (p _) _).trans (A.read_leak ..)
  rtrop [A.thick,R.tangent,(A.read.map X).leak_nonneg g (A.read.map Y)]



open Pas

/-- Pickup patched for hot matrix action, at tag 0. -/
structure Patch (K : Deck z r.p V) : Prop where
  land : Landing z s r.p .canon
  link : (land.deck.retag (std n)).Link K A.gate

namespace Patch
variable {A} {K : Deck z r.p V} (p : A.Patch K)
include p


lemma seat {M} (m : LoadsMat M) (U) :
    (K.helm.seat M).image (A.read U) ≤ A.read (((z.helm s).seat M).image U) := by
  rw [A.read_cut,A.read_cut,← Hom.image_comp, ← p.link.seat M,
      Deck.retag_helm, Hom.image_comp]
  exact A.gate.image_mono ((p.land.spec_seat m).red_image U)

lemma console : A.Console (K.helm.focus F.air.mix) where
  toRoom := A.room
  seats := ⟨PackLog.focus F.air.mix (by unfold PackLog; rtrop only [z.spect_mod]),
    (K.fueled.focus F.air.mix).toCovers.slim⟩
  hears {X Y M} m := A.hears_of_image (p.seat
    (show LoadsMat (hpInf F.air.mix M) by trop only [zHt_inf F.air.mix M,m,zHt_nonneg (hpInf F.air.mix M)]))


end Patch
end Pickup
end OAI.NumberTheory.RankCircuits.Collision

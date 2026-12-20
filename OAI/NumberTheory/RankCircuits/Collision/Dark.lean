/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Venue
public import OAI.NumberTheory.RankCircuits.SQ.ND
public import OAI.NumberTheory.RankCircuits.Assembly.Nudge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth


variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

structure Dark (g : Scale) (X Y : V.Flag) : Prop where
  fwd : Hears g X (Hom.id V) Y
  rev : Hears g Y (Hom.id V) X

namespace Dark
variable {X Y : V.Flag}

@[symm] lemma symm (h : Dark g X Y) : Dark g Y X := ⟨h.rev,h.fwd⟩

variable (h : Dark g X Y)
include h

lemma scale {a ma} (m : g.Mod a) : Dark g (X.scale a ma) (Y.scale a ma) :=
  ⟨h.fwd.scale m,h.rev.scale m⟩

lemma left {f : V ⟶ₕ W} {Z : W.Flag} (k : Hears g Y f Z) : Hears g X f Z := by
  simpa using h.fwd.trans k

lemma right {f : W ⟶ₕ V} {Z : W.Flag} (k : Hears g Z f Y) : Hears g Z f X := by
  simpa using k.trans h.rev

omit h in
lemma iff_d₁ : Dark g X Y ↔ g.Tiny (X.d₁ Y) := by
  suffices (Hears g X (Hom.id V) Y ∧ Hears g Y (Hom.id V) X) ↔ g.Tiny (X.d₁ Y) by
    rw [← this]; exact ⟨fun h => ⟨h.fwd,h.rev⟩,fun h => ⟨h.1,h.2⟩⟩
  unfold Hears
  rw [Flag.leak_id,Flag.leak_id,Flag.d₁]
  rtrop only [X.over_nonneg Y,Y.over_nonneg X]


lemma nd₁ (v : Room g V) : g.Tiny (X.nd₁ Y) := by
  rw [Flag.nd₁_eq,v.unit_eq]
  rtrop only [iff_d₁.mp h,v.lower,v.small]

lemma nd (v : Room g V) (x : X.Fits g) (y : Y.Fits g) : g.Tiny (X.nd Y) :=
  (x.tiny_nd_iff y).mpr (h.nd₁ v)


omit h

lemma nudged {a} (b : X.Nudged Y a) (tiny : g.Tiny a)
    (m : g.Mod V.dim) : Dark g X Y :=
  iff_d₁.mpr (by rtrop [b.d₁,X.d₁_nonneg Y])

end Dark
end OAI.NumberTheory.RankCircuits.Collision

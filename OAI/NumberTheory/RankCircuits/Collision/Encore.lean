/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Wave
public import OAI.NumberTheory.RankCircuits.Collision.Troupe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)


omit [PlaceAPI] in
lemma HX.Obj.Flag.Nudged.close_fit {G g} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag} {a}
    (h : X.Nudged Y a) (y : Y.Fits g) (m : g.Mod a) : X.Fits g := by
  obtain ⟨b,k,t⟩ := y
  exact ⟨_, k.add m, h.box t⟩

namespace Collision

omit [PlaceAPI] in
lemma roomR {s} (h : s.Good gR) : Room gR (z.main.X s) where
  small := by trop
  lower := by rw [z.main.dim_X (by trop)]; rtrop
  upper := by rw [z.main.dim_X (by trop)]; rtrop

end Collision

namespace Assembly.Cab
variable {s : Slot} {p : HParam} {ε : ℝˢ}
variable (d : Recipe) (q : Strip) (j : d.Run)

lemma fitLampR (s) (hp : NS p) : (F.lamp s p).Fits gR :=
  (F.lamp_box s hp).fits (by trop only)

lemma fitBaseR (s) (he : Rad ε) (hp : NS p) : (F.base ε p s).Fits gR := by
  rw [F.base_eq (by trop)]
  exact (F.fitLampR s hp).scale he.2.2

lemma fitPageR (he : Rad ε) (hs : s.Good gR) : (F.page d q j ε s).Fits gR :=
  (F.page_near d q j ⟨by trop, ns_std _, by trop⟩).close_fit
    (F.fitBaseR s he (ns_std _)) (by trop)


variable [SQ.Passage]

lemma fitIdealR (he : Rad ε) : (F.ideal d q j ε).Fits gR :=
  (F.wavy d q j he).near.close_fit (F.fitLampR _ (ns_std _)) (by trop)

lemma replay_goal (he : Rad ε) (x) :
    let s := q.slot ε
    gR.Tiny (((F.showPlay d q ε y₀ x s).goal j).nd
      ((F.mark d q (j.val+1) ε s • F.ideal d q j ε).scale ε⁻¹)) := by
  intro s
  have hs : s.Good gR := he.good q
  change gR.Tiny ((F.mark d q (j.val+1) ε s • F.page d q j ε s).nd _)
  simp only [Flag.smul_eq,← Iso.move_scale,Iso.nd_move]
  exact ((F.wavy d q j he).replay _).symm.nd (roomR hs)
    (F.fitPageR d q j he hs)
    ((F.fitIdealR d q j he).scale he.2.2)


end Assembly.Cab
end OAI.NumberTheory.RankCircuits

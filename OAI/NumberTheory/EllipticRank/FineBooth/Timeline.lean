/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.FineBooth.Prox
public import OAI.NumberTheory.RankCircuits.Dynamo.Start

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA hiding Solo
open Growth ScaleSeq Arena Harp Hearth Tally Dynamo

variable {z : Archive}

open Zoom

section
variable (f : Fuel) (x : (V z).Pt)

theorem run_fits (v) {g} (p : x.Fits g) : ((player z).run final 0 f x v).Fits g :=
  let ⟨a,t,m,u⟩ := p.bound
  ⟨a,m,(player z).run_box _ _ _ _ _ t u⟩

theorem shift_run (s : Shift z) (v) :
    s.act ((player z).run final 0 f x v) = (player z).run final 0 f (s.act x) v := by
  refine congrFun ((player z).run_eq f (s.act x) final_good damp_zero
    (fun v => s.act ((player z).run final 0 f x v)) (by legal) ?_ ?_).symm v
  · intro u t; rw [(player z).run_off _ _ _ t]
  intro u t
  rw [(player z).run_on _ _ final_good damp_zero t,shift_prox]

theorem down_run [z.Ukulele] (p : x.Fits topS) (v) :
    down ((player z).run final 0 f x v) = z.harp.run final 0 f (down x) v := by
  symm
  refine congrFun (z.harp.run_eq _ _ final_good damp_zero
    (fun v => down.map' ((player z).run final 0 f x v) (run_fits _ _ _ p)) (by legal) ?_ ?_) v
  · intro u t; rw [Arena.Obj.Drop.map',(player z).run_off _ _ _ t]
  intro u t
  simp only [Arena.Obj.Drop.map']
  rw [(player z).run_on _ _ final_good damp_zero t]
  exact down_prox _ _ _ (fun _ => run_fits _ _ _ p)
end

section
variable (i : Marker) (c : Cmd) (x : (V z).Pt)

theorem shift_advance (s : Shift z) :
    s.act ((player z).advance i c x) = (player z).advance i c (s.act x) := by
  unfold Instrument.advance Instrument.pulse Instrument.stage Instrument.duoseg Instrument.single
  split
  · simp only [shift_prox,shift_run]
  rw [Arena.Obj.Iso.map_seg,shift_run,shift_run]

theorem down_advance [z.Ukulele] (p : x.Fits topS) :
    down ((player z).advance i c x) = z.harp.advance i c (down x) := by
  unfold Instrument.advance
  split
  · unfold Instrument.pulse Instrument.stage
    rw [down_prox _ _ _ (fun _ => run_fits _ _ _ p)]
    simp only [down_run _ x p]
  unfold Instrument.duoseg Instrument.single
  rw [down.seg (run_fits _ _ _ p) (run_fits _ _ _ p)
      (tracks_res (by trop : topS ≤ S) (by trop : topS.Mod c.duo.ratio)),
    down_run _ x p,down_run _ x p]
end

variable (init : (V z).Pt)

theorem timeline_fits (h i) {g} (p : init.Fits g) :
    ((player z).timeline init h i).Fits g :=
  let ⟨b,n,m,t⟩ := p.bound
  ⟨b,m,(((player z).rewinds init h _ n t).fixed (by legal) (by legal) (by rich)).2 i⟩

theorem shift_start (s : Shift z) (h) :
    s.act ((player z).start init h) = (player z).start (s.act init) h := by
  suffices (player z).timeline (s.act init) h = fun j => s.act ((player z).timeline init h j) from
    (congrFun this h.pos).symm
  obtain ⟨b,n,t⟩ := (s.act init).exists_box
  refine ((player z).rewinds _ _ _ n t).frozen_eq (by legal) (by legal) (by legal) ?_
  funext i
  rw [(player z).timeline_eq init h i]
  unfold Instrument.rewind Instrument.skip
  split
  · exact shift_advance ..
  rfl

theorem down_start [z.Ukulele] (p : init.Fits topS) (h) :
    down ((player z).start init h) = z.harp.start (down init) h := by
  suffices z.harp.timeline (down init) h =
      fun j => down.map' ((player z).timeline init h j) (timeline_fits init h j p) from
    (congrFun this h.pos).symm
  obtain ⟨b,n,t⟩ := (down init).exists_box
  refine (z.harp.rewinds _ _ _ n t).frozen_eq (by legal) (by legal) (by legal) ?_
  funext i
  simp only [Arena.Obj.Drop.map']
  rw [(player z).timeline_eq init h i]
  unfold Instrument.rewind Instrument.skip
  split
  · exact down_advance _ _ _ (timeline_fits init h _ p)
  rfl

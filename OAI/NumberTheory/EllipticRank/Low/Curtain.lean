/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

theorem fresh_menu (i) : a.frosty (a.menu i) :=
  ⟨a.contained (a.range i).1 (a.range i).2,a.funds.menu i⟩

def card (i : a.S) : a.kit.out.C.Zone a.tinwire :=
  a.b.ice _ (a.fresh_menu i)

attribute [local legal] legal_menu

theorem legal_card : Legal a.card := by
  unfold card; legal

theorem hit_card (i) : a.b.pale.Hit (a.menu i) (a.card i) :=
  a.b.hit_ice _

theorem observe (i x) : (a.gate x).Matches
    (z.restrict (a.menu i) x) (a.kit.out.restrict (a.card i) x) := by
  let c := a.hit_card i
  let v := a.hit_v x
  let d := a.hit_den
  let w := z.restrict (a.menu i) x
  have e := (a.pale x).has w
  apply (a.pale x).test.mpr
  refine ⟨e,?_⟩
  have eq : a.b.white (a := a.tinwire) w.zone =
      a.b.white (a.menu i) ⊓ a.b.white (z.v x) ⊔ a.b.white z.den :=
    Film.byFrame fun j => by
      rw [a.b.frame_white e, Film.frame_sup, Film.frame_inf,
          a.b.frame_white c.has,a.b.frame_white v.has,a.b.frame_white d.has]
      rfl
  change Screens (a.b.white (a := a.tinwire) w.zone) _
  rw [eq]
  exact (c.screens.inf v.screens).sup d.screens

theorem good (i) (h : GoodCut z a.grid (a.menu i)) :
    GoodCut a.kit.out a.lineup (a.card i) :=
  let e := a.hit_card i
  a.performance.good h (a.observe i) (a.b.beat_zero (a.fresh_menu i) e h.ht)
    (fun A => e.carries (a.engine.track A) e (h.track A))
    (fun M => e.carries (a.lineup.strut M) e (h.strut M))

abbrev win : Outcome a where
  b := a.kit
  pages := a.pass_pages
  render := a.performance
  discount := a.discount_low
  grid := a.lineup
  menu := a.card
  legal_menu := a.legal_card
  menu_matches := a.observe
  good := a.good
  total := a.performance.total a.total
  ht_MM := a.ht_MM

end Ask

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Tally.Pre
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.Cash.NSA

public meta section

namespace OAI.NumberTheory.RankCircuits.Tally

open Lean Meta Elab Tactic
open Parser.Tactic (optConfig)

/-- `cash` with tally-preprocessing of inputs and target. -/
scoped syntax (name := tallyCash) &"tally_cash" (ppSpace &"only")?
  (" [" term,* "]")? : tactic

/-- `trop` with tally-preprocessing of inputs and target. -/
scoped syntax (name := tallyTrop) &"tally_trop" optConfig
  (ppSpace &"only")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

namespace Engine.Pre

declare_config_elab elabTrop Tropic.Config

@[tactic tallyCash]
def evalCash : Tactic
  | `(tactic| tally_cash $[only%$o]? $[[$args,*]]?) =>
    withMainContext do
      let g ← getMainGoal
      let solver : Solver := fun goal input =>
        Cash.proveMeta goal {} input false (NameSet.empty.insert ``moderateRes)
      finish g solver { zetaDelta := true }
        (args.map (·.getElems) |>.getD #[]) o.isNone
  | _ => throwUnsupportedSyntax

@[tactic tallyTrop]
def evalTrop : Tactic
  | `(tactic| tally_trop $cfg:optConfig $[only%$o]? $[[$args,*]]? $[unfold [$us,*]]?) =>
    withMainContext do
      let g ← getMainGoal
      let cfg ← elabTrop cfg
      let us ← Cash.resolveUnfold (us.map (·.getElems) |>.getD #[])
      let solver : Solver := fun goal input =>
        withNewMCtxDepth <| Tropic.proveMeta {} cfg false goal none input
      finish g solver { zetaDelta := cfg.zetaDelta, «unfold» := us }
        (args.map (·.getElems) |>.getD #[]) o.isNone
  | _ => throwUnsupportedSyntax

end Engine.Pre
end OAI.NumberTheory.RankCircuits.Tally

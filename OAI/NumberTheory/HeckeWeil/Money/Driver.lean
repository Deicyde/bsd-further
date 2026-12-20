/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Money.Oracle

public meta section
namespace OAI.NumberTheory.HeckeWeil.Money
open Lean Meta Search

/-- Configuration for `money`. -/
structure Config where
  /-- Search budget (approximate work units). -/
  budget : Nat := 160000
  deriving Inhabited

namespace Driver

/-- Merge repeated comparisons. -/
def dedup (fs : Array Input) : Array Input := Id.run do
  let mut seen : Std.HashMap (Nat × Nat × Option Rel) Nat := {}
  let mut out := #[]
  for f in fs do
    let k := (f.x, f.y, f.rel)
    if let some i := seen[k]? then
      out := out.modify i fun g =>
        { g with focus := f.focus || g.focus
                 gap? := g.gap? <|> f.gap?
                 gapRev? := g.gapRev? <|> f.gapRev? }
    else
      seen := seen.insert k out.size
      out := out.push f
  return out

/-- Run the solver in slices. Ramp up theory strength on reaching a
putative countermodel. The budget is checked between slices. -/
partial def race (o : Oracle) (top k budget : Nat) (s : Session) : MetaM Expr := do
  if s.work ≥ budget then throwError "money failed (search budget)"
  Core.checkSystem "money"
  let (stop, s) := Search.run (o.pick k) s (s.work + 6000)
  match stop with
  | .proof t => return t.get
  | .limit => race o top k budget s
  | .stuck =>
    if k < top then race o top (k + 1) budget s
    else throwError "money failed (reached a candidate model)"

def solve (p : Problem) (cfg : Config) : MetaM Expr := do
  let p := { p with inputs := dedup p.inputs }
  let base := Closure.start p false
  -- Use logarithms only in the presence of multiplicative operations.
  let logs := base.live.any fun i => match base.arena.op i with
    | .mul x _ => (base.arena.term x).posQ?.isNone
    | .pow .. | .sqrt .. | .inv .. | .rpow .. | .log .. | .exp .. => true
    | _ => false
  let (w, db) := (Closure.finish (if logs then Closure.start p true else base)).database
  let o := Oracle.mkFor w db
  let s := Search.add (Search.start w.arena.v w.arena.terms.size) db.rules
  let top := if logs then 3 else 0
  race o top (min 1 top) cfg.budget (s.charge (2 * db.rules.size))

/-- Split conjunctions. Solve each distinct leaf goal separately. -/
partial def split (reader : Parser.Reader) (leaf : Expr → MetaM Expr)
    (type : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Expr := withIncRecDepth do
  if let some pf := (← get)[type]? then return pf
  let pair ← liftM (withNewMCtxDepth ((Parser.conjunction? type reader).run' {}) : MetaM _)
  let pf ← if let some (a, b) := pair then
    pure (mkApp4 (mkConst ``And.intro) a b (← split reader leaf a) (← split reader leaf b))
  else liftM (leaf type)
  modify (·.insert type pf)
  return pf

end Driver

/-- Optional customization for tactic wrappers. Entries in `unfolds`
as in `money_unfold`, with the same caveats.
Proof terms as usual must be well-typed. See `OAI.NumberTheory.HeckeWeil.Money`. -/
structure Setup where
  unfolds : Array Name := #[]
  hooks : Array Hook := #[]

/-- Prove the target using explicit proofs and optionally the local context.
Wrappers can supply hooks. -/
def prove (type : Expr) (args : Array Expr := #[]) (only := false)
    (cfg : Config := {}) (s : Setup := {}) : MetaM Expr := do
  let type ← instantiateMVars type
  unless ← isProp type do throwError "money expected a Prop goal"
  let mut locals := #[]
  if !only then
    locals := (← getPropHyps).reverse.map fun id =>
      { pf := mkFVar id, focus := false : Parser.Argument }
  let facts := args.map (fun pf => { pf := pf : Parser.Argument }) ++ locals
  let ext := extension.getState (← getEnv)
  let reader : Parser.Reader :=
    { ext := { ext with unfold := s.unfolds.foldl NameSet.insert ext.unfold } }
  let leaf := fun type => withLocalDeclD `against (mkNot type) fun h => do
    let p ← Parser.collect reader (#[{ pf := h }] ++ facts) s.hooks
    let pf ← mkAuxTheorem (mkConst ``False) (← Driver.solve p cfg) (zetaDelta := true)
    return mkApp2 (mkConst ``Classical.byContradiction) type (← mkLambdaFVars #[h] pf)
  (Driver.split reader leaf type).run' {}

open Elab Tactic

declare_config_elab elabConfig Config

syntax moneyArgs := optConfig (&" only")? (" [" term,* "]")?

syntax (name := moneyTac) &"money" moneyArgs : tactic

/-- Entry for `money`-like tactics: `moneyArgs` syntax, optional hooks. -/
def evalMoney (stx : TSyntax ``moneyArgs) (s : Setup := {}) : TacticM Unit := do
  let `(tactic| money $cfg:optConfig $[only%$only]? $[[$args,*]]?) ←
      `(tactic| money $stx:moneyArgs)
    | throwUnsupportedSyntax
  let goal ← getMainGoal
  goal.withContext do
    let cfg ← elabConfig cfg
    let args ← if let some args := args then
      args.getElems.mapM fun t => elabTerm t none
    else pure #[]
    goal.checkNotAssigned `money
    let pf ← prove (← goal.getType) args only.isSome cfg s
    unless ← goal.checkedAssign pf do throwError "failed money assignment"
  replaceMainGoal []

@[tactic moneyTac] def moneyTacElab : Tactic :=
  fun stx => evalMoney ⟨stx[1]⟩

end OAI.NumberTheory.HeckeWeil.Money

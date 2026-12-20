import Lean
/-!
A linter, loaded with `lean --plugin`, that reports tactic steps whose effect the finished proof never uses:
steps that add hypotheses, put a rewritten hypothesis in place of an old one, or clear hypotheses.

A step is reported when it replaces the main goal by one goal with the same target and the proof of the new
goal needs no hypothesis that the step added, renamed or changed.  "Needed" follows the term: the value of a `have`
or `let`, or the argument of a beta-redex, counts only when its variable is needed in turn, so chains of
steps that only feed each other are all reported.

Output, one warning per step:
`DEADSTEP l1:c1-l2:c2 kind=<syntax kind> names=<added names> refs=<l:c-l:c of later mentions>`
-/
open Lean Elab Command

namespace DeadSteps

structure LS where
  marks : FVarIdSet := {}
  next : Nat := 0
  steps : Nat := 0

abbrev LM := StateT LS (Except Unit)

def budget : Nat := 3000000

def fresh : LM FVarId := do
  let s ← get
  let f : FVarId := ⟨Name.mkNum `_deadsteps s.next⟩
  set { s with next := s.next + 1, marks := s.marks.insert f }
  pure f

mutual
/-- The marked free variables that `e` needs. -/
partial def live (e : Expr) : LM FVarIdSet := do
  modify fun s => { s with steps := s.steps + 1 }
  if (← get).steps > budget then throw ()
  if !e.hasFVar then return {}
  match e with
  | .fvar f => return if (← get).marks.contains f then ({} : FVarIdSet).insert f else {}
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``letFun && args.size ≥ 4 then
      redex args[3]! (args[2]! :: (args.extract 4 args.size).toList)
    else if fn.isLambda then redex fn args.toList
    else
      let mut r ← live fn
      for a in args do r := (← live a).foldl (fun acc f => acc.insert f) r
      return r
  | .lam _ t b _ | .forallE _ t b _ =>
    let r ← live t
    return (← live b).foldl (fun acc f => acc.insert f) r
  | .letE _ t v b _ =>
    let f ← fresh
    let r ← live (b.instantiate1 (.fvar f))
    if r.contains f then
      let r := (← live t).foldl (fun acc f => acc.insert f) (r.erase f)
      return (← live v).foldl (fun acc f => acc.insert f) r
    else return r
  | .mdata _ b => live b
  | .proj _ _ b => live b
  | _ => return {}

partial def redex (fn : Expr) (args : List Expr) : LM FVarIdSet := do
  match fn, args with
  | .lam _ t b _, v :: rest =>
    let f ← fresh
    let r ← redex (b.instantiate1 (.fvar f)) rest
    if r.contains f then
      let r := (← live t).foldl (fun acc f => acc.insert f) (r.erase f)
      return (← live v).foldl (fun acc f => acc.insert f) r
    else return r
  | .mdata _ fn, args => redex fn args
  | fn, [] => live fn
  | fn, args =>
    let mut r ← live fn
    for a in args do r := (← live a).foldl (fun acc f => acc.insert f) r
    return r
end

/-- Without annotations: the first goal of a block and the goal after a `have` differ by one. -/
partial def strip (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (strip b)
    | _ => none

structure Step where
  stx : Syntax
  range : Lean.Syntax.Range
  added : Array (FVarId × Name)

structure Acc where
  steps : Array Step := #[]
  seen : Std.HashSet (Nat × Nat) := {}
  refs : Array (FVarId × Lean.Syntax.Range) := #[]

/-- Is this step one whose effect the finished proof never uses?  `final` is the metavariable context at the
end of the enclosing tactic block.  The step must leave one main goal with the same target, and the proof of
the new goal must need none of the hypotheses that are new (added, or put in place of an old one).  Then that
proof is a proof
of the old goal as it stands.  A hypothesis that keeps its identity under a new name or type counts as new.
A step that only clears hypotheses, or changes nothing, qualifies too. -/
def check (ti : TacticInfo) (final : MetavarContext) : Option (Array (FVarId × Name)) := do
  let g :: restB := ti.goalsBefore | none
  let g' :: restA := ti.goalsAfter | none
  if g == g' || restA != restB then none
  let d ← final.findDecl? g
  let d' ← final.findDecl? g'
  let (t, _) := instantiateMVarsCore final d.type
  let (t', _) := instantiateMVarsCore final d'.type
  if strip t != strip t' then none
  -- A step that puts a hypothesis in a new place takes the later ones out and in again, under new identities.
  -- Such a hypothesis counts as kept when an old one of the same name and type has gone.
  let mut added : Array (FVarId × Name) := #[]
  let mut newIds : Array Expr := #[]
  let mut oldIds : Array Expr := #[]
  let mut taken : FVarIdSet := {}
  for ld' in d'.lctx do
    match d.lctx.find? ld'.fvarId with
    | some ld =>
      -- same identity under a new name or type (rename, change at): dead only if the proof does not need it
      let (a, _) := instantiateMVarsCore final ld.type
      let (b, _) := instantiateMVarsCore final ld'.type
      if ld.userName != ld'.userName || strip a != strip b then
        added := added.push (ld'.fvarId, ld'.userName)
    | none =>
      let (b, _) := instantiateMVarsCore final ld'.type
      let b := strip (b.replaceFVars newIds oldIds)
      let mut found := false
      for ld in d.lctx do
        if found then break
        if ld.userName == ld'.userName && !d'.lctx.contains ld.fvarId && !taken.contains ld.fvarId
            && !ld.userName.hasMacroScopes then
          let (a, _) := instantiateMVarsCore final ld.type
          if strip a == b then
            found := true
            taken := taken.insert ld.fvarId
            newIds := newIds.push (.fvar ld'.fvarId)
            oldIds := oldIds.push (.fvar ld.fvarId)
      if !found then added := added.push (ld'.fvarId, ld'.userName)
  let (v, _) := instantiateMVarsCore final (.mvar g')
  if v.hasMVar then none
  let marks : FVarIdSet := added.foldl (fun acc (f, _) => acc.insert f) {}
  match (live v).run { marks := marks } with
  | .ok (r, _) => if added.any fun (f, _) => r.contains f then none else some added
  | .error _ => none

partial def walk (outer : Option MetavarContext) (t : InfoTree) : StateM Acc Unit := do
  match t with
  | .context _ t => walk outer t
  | .node (.ofTacticInfo ti) cs =>
    let final := outer.getD ti.mctxAfter
    if let some r := ti.stx.getRange? (canonicalOnly := true) then
      if let some added := check ti final then
        let key := (r.start.byteIdx, r.stop.byteIdx)
        if !(← get).seen.contains key then
          modify fun a => { a with seen := a.seen.insert key, steps := a.steps.push ⟨ti.stx, r, added⟩ }
    for c in cs do walk (some final) c
  | .node (.ofTermInfo ti) cs =>
    if let .fvar f := ti.expr then
      if let some r := ti.stx.getRange? (canonicalOnly := true) then
        modify fun a => { a with refs := a.refs.push (f, r) }
    for c in cs do walk outer c
  | .node _ cs => for c in cs do walk outer c
  | .hole _ => pure ()

def deadSteps : Linter where
  run _stx := do
    let trees ← getInfoTrees
    let fm ← getFileMap
    let mut acc : Acc := { steps := #[], seen := {}, refs := #[] }
    for t in trees do
      acc := ((walk none t).run acc).2
    let show_ (r : Lean.Syntax.Range) : String :=
      let a := fm.toPosition r.start
      let b := fm.toPosition r.stop
      s!"{a.line}:{a.column}-{b.line}:{b.column}"
    for s in acc.steps do
      -- a step nested in a reported step is covered by it
      if acc.steps.any fun o => (o.range.start < s.range.start && s.range.stop ≤ o.range.stop) ||
          (o.range.start ≤ s.range.start && s.range.stop < o.range.stop) then continue
      let names := ",".intercalate (s.added.map fun (_, n) => toString n).toList
      let mut refs : Array String := #[]
      for (f, r) in acc.refs do
        if s.added.any (·.1 == f) && r.start ≥ s.range.stop then refs := refs.push (show_ r)
      let refList := ",".intercalate refs.toList
      logWarningAt s.stx (.ofFormat (.text s!"DEADSTEP {show_ s.range} kind={s.stx.getKind} names=[{names}] refs=[{refList}]"))

initialize addLinter deadSteps

end DeadSteps

import Lean
/-!
A linter, loaded with `lean --plugin` and run with `-DElab.async=false`, that reports for every namespace
named by an `open` command whether anything in its scope needed it.

Evidence that a namespace is needed:

* `used`: an identifier (or the namespace of a later `open`) resolves differently when the namespace is
  taken out of the open declarations, and the constant the elaborator chose is no longer among the candidates;
* `syn`: a syntax node whose kind is declared in the namespace occurs in its scope (scoped notation);
* `inst`: a constant declared in its scope mentions a scoped instance of the namespace.

`kinds` lists the scoped extensions that hold entries for the namespace, so a reader can tell which of the
three kinds of evidence could apply at all.  `dup` marks a namespace that was already open.

Output, one warning per namespace, when its scope ends:
`OPENUSE line:col cmd=<line of the command> idx=<i>/<n> form=<simple|scoped|in-simple|in-scoped> ns=<name>
 used=0|1 dup=0|1 syn=0|1 inst=0|1 kinds=[..] why=<first evidence>`
-/
open Lean Elab Command

namespace Opens

structure Item where
  stx : Syntax
  cmdLine : Nat
  idx : Nat
  n : Nat
  form : String
  nss : List Name
  level : Nat
  used : Bool := false
  why : String := ""
  dup : Bool := false
  syn : Bool := false
  inst : Bool := false
  kinds : Array Name := #[]
  insts : Array Name := #[]

structure St where
  items : Array Item := #[]
  prevOpen : List OpenDecl := []
  seen : NameSet := {}
  deriving Inhabited

initialize st : IO.Ref St ← IO.mkRef {}

def withoutNss (ods : List OpenDecl) (nss : List Name) : List OpenDecl :=
  ods.filter fun
    | .simple ns _ => !nss.contains ns
    | _ => true

/-- Scoped extensions with entries for one of the namespaces, and the scoped instances among them. -/
def scopedInfo (env : Environment) (nss : List Name) : IO (Array Name × Array Name) := do
  let mut kinds : Array Name := #[]
  for ext in (← scopedEnvExtensionsRef.get) do
    let s := ext.ext.getState env
    if nss.any (s.scopedEntries.map.contains ·) then kinds := kinds.push ext.descr.name
  let si := Lean.Meta.instanceExtension.ext.getState env
  let mut insts : Array Name := #[]
  for ns in nss do
    if let some es := si.scopedEntries.map.find? ns then
      for e in es do
        if let some n := e.globalName? then insts := insts.push n
  return (kinds, insts)

/-- Does dropping the namespaces change how `id` resolves, in a way that loses the chosen constant? -/
def needs (env : Environment) (opts : Options) (cur : Name) (ods : List OpenDecl) (id : Name)
    (c? : Option Name) (nss : List Name) : Bool :=
  let a := ResolveName.resolveGlobalName env opts cur ods id
  let b := ResolveName.resolveGlobalName env opts cur (withoutNss ods nss) id
  if a == b then false
  else match c? with
    | some c => !(b.any (·.1 == c))
    | none => true

def isLocal (lctx : LocalContext) : Name → Bool
  | id@(.str p _) => (lctx.findFromUserName? id).isSome || isLocal lctx p
  | _ => false

partial def idents (stx : Syntax) (acc : Array Syntax) : Array Syntax :=
  match stx with
  | .ident .. => acc.push stx
  | .node _ _ args => args.foldl (fun a s => idents s a) acc
  | _ => acc

partial def kindsOf (stx : Syntax) (acc : NameSet) : NameSet :=
  match stx with
  | .node _ k args => args.foldl (fun a s => kindsOf s a) (acc.insert k)
  | _ => acc

def mark (ref : IO.Ref (Array Item)) (env : Environment) (opts : Options) (cur : Name) (ods : List OpenDecl)
    (id : Name) (c? : Option Name) : IO Unit := do
  let items ← ref.get
  let mut out := items
  let mut changed := false
  for h : i in [0:items.size] do
    let it := items[i]
    if !it.used && (it.form == "simple" || it.form == "in-simple") then
      if needs env opts cur ods id c? it.nss then
        out := out.set! i { it with used := true, why := toString id }
        changed := true
  if changed then ref.set out

def emit (it : Item) : CommandElabM Unit := do
  let fm ← getFileMap
  let p := match it.stx.getPos? with
    | some p => fm.toPosition p
    | none => ⟨0, 0⟩
  let b (x : Bool) : Nat := if x then 1 else 0
  let ks := ",".intercalate (it.kinds.toList.map toString)
  let txt : String := s!"OPENUSE {p.line}:{p.column} cmd={it.cmdLine} idx={it.idx}/{it.n} form={it.form} ns={it.stx.getId} used={b it.used} dup={b it.dup} syn={b it.syn} inst={b it.inst} kinds=[{ks}] why={it.why}"
  logWarningAt it.stx (MessageData.ofFormat (Std.Format.text txt))

/-- The namespaces an `open` command names, with their form. -/
def openIds (c : Syntax) : Array Syntax × String :=
  let d := c[1]
  if d.getKind == ``Parser.Command.openSimple then (d[0].getArgs, "simple")
  else if d.getKind == ``Parser.Command.openScoped then (d[1].getArgs, "scoped")
  else (#[], "other")

def opens : Linter where
  run stx := do
    let env ← getEnv
    let opts ← getOptions
    let fm ← getFileMap
    let scopes ← getScopes
    let lvl := scopes.length
    let scope := scopes.head!
    let cur := scope.currNamespace
    let s ← st.get
    -- scopes that ended
    let (gone, live) := s.items.partition (·.level > lvl)
    for it in gone do emit it
    let mut items := live
    let lineOf (c : Syntax) : Nat := match c.getPos? with
      | some p => (fm.toPosition p).line
      | none => 0
    -- `open … in`: judged on this command alone
    let mut inner := stx
    let mut inItems : Array Item := #[]
    while inner.getKind == ``Parser.Command.in do
      let c := inner[0]
      if c.getKind == ``Parser.Command.open then
        let (ids, form) := openIds c
        for h : i in [0:ids.size] do
          let nss := ResolveName.resolveNamespace env cur scope.openDecls ids[i].getId
          let (kinds, insts) ← scopedInfo env nss
          let dup := form == "simple" && !nss.isEmpty && nss.all fun ns => scope.openDecls.contains (.simple ns [])
          inItems := inItems.push {
            stx := ids[i], cmdLine := lineOf c, idx := i, n := ids.size, form := "in-" ++ form, nss := nss,
            level := 0, kinds := kinds, insts := insts, dup := dup }
      inner := inner[2]
    let nIn := inItems.size
    -- a plain `open`: it may need earlier ones, and it starts new items
    let mut newItems : Array Item := #[]
    if stx.getKind == ``Parser.Command.open then
      let (ids, form) := openIds stx
      let first := if ids.isEmpty then (idents stx[1] #[]).extract 0 1 else ids
      for id in first do
        let a := ResolveName.resolveNamespace env cur s.prevOpen id.getId
        items := items.map fun it =>
          if !it.used && it.form == "simple" &&
              ResolveName.resolveNamespace env cur (withoutNss s.prevOpen it.nss) id.getId != a then
            { it with used := true, why := s!"open {id.getId}" }
          else it
      for h : i in [0:ids.size] do
        let nss := ResolveName.resolveNamespace env cur scope.openDecls ids[i].getId
        let (kinds, insts) ← scopedInfo env nss
        let dup := form == "simple" && !nss.isEmpty && nss.all fun ns => s.prevOpen.contains (.simple ns [])
        newItems := newItems.push {
          stx := ids[i], cmdLine := lineOf stx, idx := i, n := ids.size, form := form, nss := nss,
          level := lvl, kinds := kinds, insts := insts, dup := dup }
    -- identifiers
    let ref ← IO.mkRef (inItems ++ items)
    for t in (← getInfoTrees) do
      t.visitM' (preNode := fun ctx info _ => do
        if let .ofTermInfo ti := info then
          if ti.stx.isIdent then
            let id := ti.stx.getId
            unless id.hasMacroScopes || isLocal ti.lctx id do
              mark ref ctx.env ctx.options ctx.currNamespace ctx.openDecls id ti.expr.getAppFn.constName?
        return true)
    if inner.getKind != ``Parser.Command.declaration then
      for i in idents inner #[] do
        unless i.getId.hasMacroScopes do
          mark ref env opts cur scope.openDecls i.getId none
    let mut all ← ref.get
    -- scoped syntax
    let ks := (kindsOf stx {}).toList
    all := all.map fun it =>
      if !it.syn && !it.kinds.isEmpty && ks.any (fun k => it.nss.any (·.isPrefixOf k)) then { it with syn := true }
      else it
    -- scoped instances in the constants this command added
    let mut seen := s.seen
    let mut usedNow : NameSet := {}
    let wanted := all.any fun it => !it.inst && !it.insts.isEmpty
    let fresh := env.constants.map₂.foldl (init := #[]) fun acc n ci => if seen.contains n then acc else acc.push (n, ci)
    for (n, ci) in fresh do
      seen := seen.insert n
      if wanted then
        usedNow := ci.getUsedConstantsAsSet.foldl (init := usedNow) fun a c => a.insert c
    if wanted then
      all := all.map fun it =>
        if !it.inst && it.insts.any usedNow.contains then { it with inst := true } else it
    for it in all.extract 0 nIn do emit it
    items := all.extract nIn all.size ++ newItems
    if Parser.isTerminalCommand stx then
      for it in items do emit it
      items := #[]
    st.set { items, prevOpen := scope.openDecls, seen }

initialize addLinter opens

end Opens

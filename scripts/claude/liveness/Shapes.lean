import Lean
/-!
Statements and definitions of the project with every project constant replaced by a numbered placeholder
(numbered by first occurrence), universe levels erased and binder names ignored.  Two declarations with the
same shape say the same thing about different project objects: a development carried out twice shows up as
many such pairs with a consistent correspondence between the objects.

`H name kind typeShape nExternal projectConstant*`   one line per project declaration (statement shape)
`V name valueShape projectConstant*`                 for definitions, the shape of the body
A shape of 0 means the term was too large to normalise.

usage: shapes ROOT_MODULE OUT_FILE     (LEAN_PATH must contain every .olean)
-/
open Lean

structure S where
  ids : Std.HashMap Name Nat := {}
  order : Array Name := #[]
  ext : Std.HashSet Name := {}
  steps : Nat := 0

abbrev M := StateT S (Except Unit)

def budget : Nat := 400000

partial def shape (isProj : Name → Bool) (e : Expr) : M Expr := do
  modify fun s => { s with steps := s.steps + 1 }
  if (← get).steps > budget then throw ()
  let key (n : Name) : M Name := do
    if isProj n then
      let s ← get
      match s.ids[n]? with
      | some i => pure (Name.mkNum `p i)
      | none =>
        let i := s.order.size
        set { s with ids := s.ids.insert n i, order := s.order.push n }
        pure (Name.mkNum `p i)
    else
      modify fun s => { s with ext := s.ext.insert n }
      pure n
  match e with
  | .const n _ => return .const (← key n) []
  | .app f x => return .app (← shape isProj f) (← shape isProj x)
  | .lam _ t b _ => return .lam `x (← shape isProj t) (← shape isProj b) .default
  | .forallE _ t b _ => return .forallE `x (← shape isProj t) (← shape isProj b) .default
  | .letE _ t v b _ => return .letE `x (← shape isProj t) (← shape isProj v) (← shape isProj b) false
  | .mdata _ b => shape isProj b
  | .proj s i b => return .proj (← key s) i (← shape isProj b)
  | .sort _ => return .sort .zero
  | e => return e

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opq" | .axiomInfo _ => "ax"
  | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"

unsafe def run (root : Name) (out : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024) (loadExts := false)
  let mods := env.allImportedModuleNames
  let isOAI := mods.map fun m => m.getRoot == `OAI
  let isProj (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => isOAI[idx.toNat]!
    | none => false
  let h ← IO.FS.Handle.mk out .write
  let mut count := 0
  let mut big := 0
  for (n, ci) in env.constants.map₁.toList do
    if !isProj n then continue
    match ci with
    | .recInfo _ | .quotInfo _ => continue
    | _ => pure ()
    if n.isInternal && !isPrivateName n then continue
    count := count + 1
    match (shape isProj ci.type).run {} with
    | .ok (t, s) =>
      let cs := s.order.foldl (fun acc c => acc ++ " " ++ toString c) ""
      h.putStrLn s!"H {n} {kindOf ci} {t.hash}.{s.steps} {s.ext.size}{cs}"
    | .error _ =>
      big := big + 1
      h.putStrLn s!"H {n} {kindOf ci} 0 0"
    if let .defnInfo d := ci then
      match (shape isProj d.value).run {} with
      | .ok (t, s) =>
        let cs := s.order.foldl (fun acc c => acc ++ " " ++ toString c) ""
        h.putStrLn s!"V {n} {t.hash}.{s.steps}{cs}"
      | .error _ => h.putStrLn s!"V {n} 0"
  h.flush
  IO.eprintln s!"{count} project declarations, {big} statements too large"

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [root, out] => run root.toName out; return 0
  | _ => IO.eprintln "usage: shapes ROOT_MODULE OUT_FILE"; return 1

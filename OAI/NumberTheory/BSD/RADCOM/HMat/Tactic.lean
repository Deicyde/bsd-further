/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock
public import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic

/-!
# Closing block-matrix identities
-/

public section

open Lean.Parser.Term

/-- `hmat [h₁, h₂]` proves a block-matrix identity. Applies `hblock` to
expand the target and hints into leaf equations, then `qmat` for algebra.

Inverse of `A : HMat ι` is treated as an atom. When providing an inverse
relation, use `A⁻¹.mat`, not `A.mat⁻¹`, so the syntax matches.

See `OAI.NumberTheory.BSD.RADCOM.HMat.HBlock` and `OAI.NumberTheory.BSD.RADCOM.QMat.Tactic` for scope and limitations.
-/
syntax &"hmat" (" [" term,* "]")? : tactic

macro_rules
| `(tactic| hmat) => `(tactic| (hblock <;> qmat))
| `(tactic| hmat [$args,*]) => do
  let mut t ← `(True.intro)
  for arg in args.getElems.reverse do
    t ← `(And.intro $arg $t)
  `(tactic|
    (have hp := $t
     revert hp
     hblock <;> (intro hp; qmat [hp])))

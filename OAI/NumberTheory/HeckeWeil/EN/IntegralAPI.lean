/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.EmLaws
public import OAI.NumberTheory.HeckeWeil.EN.Tiny
public import OAI.NumberTheory.HeckeWeil.EN.Image
public import OAI.NumberTheory.HeckeWeil.EN.RankFusion
public import OAI.NumberTheory.HeckeWeil.EN.FunctorOps
public import OAI.NumberTheory.HeckeWeil.EN.Inflate
public import OAI.NumberTheory.HeckeWeil.EN.HNState
public import OAI.NumberTheory.HeckeWeil.AR.Arith
public import OAI.NumberTheory.HeckeWeil.AR.Present
public import OAI.NumberTheory.HeckeWeil.AR.Ind

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

namespace Em
export ENProof (val_box box_le_box)
end Em

attribute [simp] ENProof.val_box ENProof.box_le_box

namespace Quasi
export ENProof (
  emit_pull le_push pull_emit emit_push pull_lower push_upper pull_upper pull_cap push_cap
  pull_anchor push_anchor pull_raise push_lowering pull_shift pull_mono pull_sup push_inf
  pull_comp pull_pair pull_neg pull_add pull_tiny gap_pull_push gap_pull len_pull_zero
  val_twist twist_cap ker_twist port_twist sup_twist)
end Quasi

export ENProof (pull_id pull_zero)
attribute [simp] ENProof.pull_id ENProof.pull_zero

namespace Onto
export ENProof (len_inflate_zero)
end Onto

namespace MonoMap
export ENProof (pull_eq_restrict restrict_anchor)
end MonoMap

variable {s : Scale} {ι : Type} {ν : ι → ℝ}

/-- Filtration presentation. -/
instance [RecognitionAPI.{1}] (G : Geo s) [ProjLaw G] [Conical G]
    (A : Reg s) : Flags (Em G A) := recognized _

namespace Sys
export ENProof (arithmetic val_emHN)
end Sys

/-- Bundling the arithmetic structure (optional). -/
abbrev Sys.arith [RecognitionAPI.{1}] (S : Sys s ν) (A : Reg s) :
    Arith ν where
  X := Em S.G A
  Y v := Em (S.L v) A
  R := S.emR
  h := S.emH
  arith := S.arithmetic A

variable {G : Geo s} {A B : Reg s}

/-- Image on indicators. -/
def pullObj [ProjLaw G] [Conical G] [RecognitionAPI.{1}] (f : Value A B)
    (U : Obj (Em G B)) : Obj (Em G A) :=
  cut (pull 0 f (ind U)) 1

end OAI.NumberTheory.HeckeWeil.Ent

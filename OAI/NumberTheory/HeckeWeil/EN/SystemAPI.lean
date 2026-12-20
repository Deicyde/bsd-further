/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.GradeAPI
public import OAI.NumberTheory.HeckeWeil.EN.System
public import OAI.NumberTheory.HeckeWeil.AR.Arith
public import OAI.NumberTheory.HeckeWeil.AR.Present

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {ι : Type} {ν : ι → ℝ}

/-- Filtration presentation. -/
instance [EmAPI] [RecognitionAPI.{1}] (G : Geo s) [ProjLaw G] [Conical G]
    (A : Reg s) : Flags (Em G A) := recognized _

namespace Sys

/-- Arithmetic on emitters and minimizer compatibility. -/
class Results (S : Sys s ν) : Prop where
  /-- Arithmetic of emitters. -/
  arithmetic [EmAPI] (A : Reg s) : Arithmetic ν (S.emR (A := A)) S.emH
  /-- Minimizer agrees with full state-space minimizer when using emitter references. -/
  val_emHN [EmAPI] {A} (V : Finset ι) (p : ∀ v, Em (S.L v) A) (f : Em S.G A) :
    (S.emHN V p f).val = S.hn V (fun v => (p v).val) f.val

export Results (arithmetic val_emHN)

end Sys

class SysAPI : Prop extends GradeAPI where
  inst {s : Scale} {ι : Type} {ν : ι → ℝ} (S : Sys s ν) : S.Results

attribute [instance] SysAPI.inst

/-- Bundling the arithmetic structure (optional). -/
abbrev Sys.arith [SysAPI] [RecognitionAPI.{1}] (S : Sys s ν) (A : Reg s) :
    Arith ν where
  X := Em S.G A
  Y v := Em (S.L v) A
  R := S.emR
  h := S.emH
  arith := S.arithmetic A

end OAI.NumberTheory.HeckeWeil.Ent

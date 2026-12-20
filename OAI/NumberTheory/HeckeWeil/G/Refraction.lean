/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Stage
public import OAI.NumberTheory.HeckeWeil.AR.Sun
public import OAI.NumberTheory.HeckeWeil.AR.Arith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR

variable {P : Type} {ν : P → ℝ}

/-- Arithmetic geometry of a register. -/
abbrev Stage.arch [RecognitionAPI.{1}] (T : Stage ν) (A : T.F) : Arith ν where
  X := T.X A
  Y v := T.Y v A
  R := T.R
  h := T.h
  arith := T.arith

end OAI.NumberTheory.HeckeWeil.G

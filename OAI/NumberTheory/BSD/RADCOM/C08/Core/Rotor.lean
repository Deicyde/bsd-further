/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.RotorDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Base
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Canonical rotor in arithmetic systems
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Ob Arr

variable [EvalTheory] {W : Coh}

namespace Rotation

variable [W.Here] {P : GoodSet} {G : QGroup} (R : Rotation (W.evalBase P) G)

/-- Canonical rotor in arithmetic systems. -/
abbrev rotor : Rotor W G where
  base := W.evalBase P
  rotation := R
  v p := W.place (some p.val)
  eval _ := Coh.Place.Ev.len

theorem rotor_law {R : Rotation (W.evalBase P) G} (h : R.Haar) : R.rotor.Law where
  haar := h
  extended p := W.extended _
  weight p := W.place_weight _
  coprime _ _ h := W.coprime (fun e => h (Subtype.ext (Option.some.inj e)))
  local_eval p ω _ := Coh.Place.Ev.local_full ω
  measurable p _ U _ _ := (Coh.Place.continuous_len _ U).measurable
  integral p _ U hl hu := (R.rotor.v p).integral_len hl hu |>.trans (by
    change W.charge U / (W.place _).weight = _
    rw [W.place_weight, div_one])
  eval_spec p ω _ _ _ hx hh :=
    Coh.Place.Ev.len_spec ω hh ((W.extended _).dom hx.toHost)
  eval_spec_mul p ω _ _ _ _ _ hx hh :=
    Coh.Place.Ev.len_spec_mul ω hh ((W.extended _).dom hx.toHost)

end Rotation
end OAI.NumberTheory.BSD.RADCOM

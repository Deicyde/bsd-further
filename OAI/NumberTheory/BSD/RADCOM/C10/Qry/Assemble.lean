/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Steps
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Room
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Tray
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Plate
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Critical
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Representation
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Covariance

/-! # QueryService wiring -/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

private theorem both [Sweep.Service] [Room.SignalStep] [Room.RecoveryStep]
    [UPTheory] {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (hG : G.Full)
    {a : ℕ} (r : Room W G a) [r.Good] [r.Φ.Optimal] :
    r.limit.Law ∧ r.Seq := by
  have rank := Kernel.rankLaw r.limit
  have pp := PP.law r.limit
  have kern : r.limit.KernelLaw := {
    unit_tray := Kernel.unit_tray r.limit
    eventually_len_tray := Kernel.eventually_len_tray r.limit
    eventually_ker_tray := Kernel.eventually_ker_tray r.limit
    eventually_ker_pin := Kernel.eventually_ker_pin r.limit
  }
  have rk := PP.ppRank r.limit
  have ll := PP.ppLL r.limit
  obtain ⟨_, _⟩ := Room.SignalStep.signal hG r
  obtain ⟨seq, star⟩ := Room.RecoveryStep.recovery hG r
  exact ⟨⟨inferInstance, rank, kern, pp, rk, ll, star⟩, seq⟩

public theorem queryService
    [Sweep.Service] [Room.SignalStep] [Room.RecoveryStep] :
    QueryService where
  law hG _ r _ _ := (both hG r).1
  seq hG _ r _ _ := (both hG r).2

end OAI.NumberTheory.BSD.RADCOM.C10

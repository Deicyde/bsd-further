/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.OfSky
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.KernelLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Service

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

theorem Kit.sweepLaw [Sweep.Service] (s : Kit) [s.OfSky] :
    Sweep.Law s.bareVol s.a := by
  obtain ⟨_, S, _, h⟩ := Kit.OfSky.sky (s := s)
  rw [h.bareVol_eq]
  exact Sweep.Service.of_sky S

end OAI.NumberTheory.BSD.RADCOM.C10

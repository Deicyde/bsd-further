/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Probe.Shelter
public import OAI.NumberTheory.RankCircuits.EC.ChipLift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open NSA Growth ScaleSeq Igneous Igneous.Freeze


theorem shelters_ell {z : Archive} (T : Torch z) : Shelters T (std z.E.ell) := by
  intro d i
  have h := T.y_good
  standardize with h
  constructor
  · exact Keys.tensorLift_chip_gauge _ _ h (d i)
  · exact fun σ v => Keys.chip_norm _ _ _ v

end OAI.NumberTheory.RankCircuits.Prism

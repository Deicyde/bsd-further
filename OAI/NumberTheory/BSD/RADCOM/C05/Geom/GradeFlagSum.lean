/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeFlag

/-!
# Grading to the product; sum identities
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} {ι : Type*}

variable [Fintype ι] (s : C.Stack ι) [LinearOrder ι] [C.Length] [C.Complete]

variable (x y : s.total.Flag)

theorem pair_chargeFlag_eq {c : ι → ℝ} (hc : Antitone c) :
    pair x (s.chargeFlag c) = ∑ i, c i * len (s.gradeFlag x i) := by
  rw [← s.pair_gradedFlag_charge x hc, gradedFlag, pair_chargeFlag]

theorem pair_chargeFlag_le (c : ι → ℝ) :
    pair x (s.chargeFlag c) ≤ ∑ i, c i * len (s.gradeFlag x i) := by
  simpa only [gradedFlag, pair_chargeFlag] using s.pair_charge_le x c

theorem sum_dist_gradeFlag :
    ∑ i, dist (s.gradeFlag x i) (s.gradeFlag y i) ^ 2 ≤ dist x y ^ 2 := by
  simpa only [gradedFlag, dist_boxFlag_sq, one_mul] using s.via_gradedFlag.dist_map_sq_le x y

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack

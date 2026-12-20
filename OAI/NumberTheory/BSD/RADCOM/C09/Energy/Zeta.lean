/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Ramps
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Formula
import OAI.NumberTheory.RankCircuits.Analytic.HW.Scalar
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Growth

/-!
# Scalar ramp estimate

Use the spectrum bound from the analytic input directly in the integrated explicit formula.
-/

noncomputable section

open Filter Set

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy.Scalar

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.Window
open OAI.NumberTheory.RankCircuits.HW.Scalar

attribute [local instance] OAI.NumberTheory.RankCircuits.Zeta.ratGal

lemma even (s : ℂ) : X (-s) = X s := by
  rw [X, show -s+1/2 = 1-(s+1/2) by ring, Zeta.xi_symm]
  rfl

lemma spectral (rh : Zeta.RH ℚ) : Spectral X 0 where
  diff := X_diff
  symmetry := ⟨1, one_ne_zero, fun z => by rw [even,one_mul]⟩
  zeros z hz := by
    have h : (z + 1/2).re = 1/2 := rh ((Zeta.xi_whole ℚ).root (z := z + 1/2) hz)
    simpa using h
  growth := Zeta.xi_smallGrowth ℚ (1/2) (by norm_num)
  center := by
    have : X 0 ≠ 0 := by simpa [X] using Zeta.no_real_zero (1/2)
    rw [analyticOrderNatAt, (X_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr this]
    rfl

lemma completion (rh : Zeta.RH ℚ) : Completion one 1 0 := by
  refine ⟨X, Zeta.C ℚ, 1/2, 2, spectral rh, by norm_num, Or.inr rfl, fun s hs => ?_⟩
  have hz : 1 < ((s:ℂ)+1/2).re := by simp; linarith [hs.gt_one]
  have hd : logDeriv X s = Zeta.formGrad ℚ (s+1/2) := by
    unfold X
    rw [← (Zeta.xi_jet ℚ hz).logDeriv_eq, logDeriv_apply, logDeriv_apply,
      deriv_comp_add_const]
  rw [tone, hd, Zeta.formGrad, Zeta.d_rat, Zeta.k_rat, arch, poles,
    show (s:ℂ)+1/2-1 = s-1/2 by ring]
  have inv (x : ℝ) : (1/(x:ℂ)).re = 1/x := by rw [← Complex.ofReal_one, ← Complex.ofReal_div]; rfl
  have h₁ := inv (s+1/2)
  have h₂ := inv (s-1/2)
  push_cast at h₁ h₂
  simp only [Complex.add_re, Complex.sub_re, h₁, h₂]
  simp
  ring

public theorem bound (rh : OAI.NumberTheory.RankCircuits.Zeta.RH ℚ) (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (fun _ _ => 1) x -
      4 * (Real.exp (x/2) + Real.exp (-x/2))) := by
  have ha : Agrees one (fun _ _ => 1) := Eventually.of_forall fun _ _ _ => rfl
  simpa only [one_mul, Nat.cast_zero, zero_mul, zero_div, add_zero, Energy.polar] using
    coarse_ramps (completion rh) ha h

end OAI.NumberTheory.BSD.RADCOM.C09.Energy.Scalar

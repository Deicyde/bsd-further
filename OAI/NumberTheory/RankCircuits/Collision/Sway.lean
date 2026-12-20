/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.EllipticRank.Down.Lane
public import OAI.NumberTheory.RankCircuits.Assembly.Dither

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth


open Prism Assembly ScaleSeq

def jit (x : lane) : ℝ := sts (jitterU x)

lemma jit_st (x) : HasSt (jitterU x) (jit x) := has_sts (by trop only [u_abs x])
lemma jit_abs (x) : |jit x| ≤ 1 := ((jit_st x).abs.le .one).mpr (.of_le (u_abs x))

variable (G : Scale)

def sway : Dither G lane where
  P := HDist.unif lane
  u x := G.res (jitterU x)
  bounds x := by rtrop only [u_abs x]
  u_legal := G.legal_res_of_mod (by legal) (fun x => by trop only [u_abs x])
  mean := by
    rw [rexpect,reval_res (g:=fun x => jitterU x) _ (by legal)
      (fun x => by trop only [u_abs x])]
    change G.res (hexpect _ _) ≺ _
    rw [u_mean_zero,Scale.res_zero]
    trop
  variance := by
    have eq x : (G.res (jitterU x))^2 = G.res ((jitterU x)^2) :=
      (Scale.res_pow (by trop only [u_abs x]) _).symm
    simp_rw [eq]
    have m x : G.Mod ((jitterU x)^2) := by trop only [u_abs x]
    rw [rexpect,reval_sub (g:=fun _ => 1 / 3) _ (G.legal_res_of_mod (by legal) m) (by legal),
      reval_res _ (by legal) m]
    change G.res (hexpect _ _) - rexpect _ (fun _ => (1: G.R) / 3) ≺ _
    rw [u_mean_sq,rexpect_const (HDist.unif lane) (1/3 : G.R)]
    rtrop +ring


lemma sway_jit (x) : HasSt ((sway G).u x) (jit x) := by
  change HasSt (G.res (jitterU x)) _
  rtrop only [jit_st x]

end OAI.NumberTheory.RankCircuits.Collision

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.MeshResidue

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth


variable {G : Scale} {J : Obj} [Testable J] {f g : J → G.R}

lemma expect_le (P : HDist J) (hf : Legal f) (hg : Legal g)
    (h : ∀ j, f j ≤ₐ[2] g j) :
    rexpect P f ≤ₐ[2] rexpect P g := by
  have := HDist.nonempty P
  obtain ⟨i,hb⟩ := (show Legal (fun j => f j - g j) by legal).exists_max
  have l := reval_mono (HDist.measure P) (by legal) (by legal) hb
  rw [reval_sub _ hf hg] at l
  change _ ≤ rexpect P (fun _ => _) at l
  rw [rexpect_const] at l
  trop only [l,h i]

structure Dither (G : Scale) (J : Obj) where
  P : HDist J
  u : J → G.R
  bounds (j : J) : |u j| ≤ 1
  u_legal : Legal u
  mean : rexpect P u ≺ 1
  variance : rexpect P (fun j => (u j)^2 - 1/3) ≺ 1


namespace Dither
variable (U : Dither G J)

attribute [legal] u_legal

open St

lemma lower (hf : Legal f) (x : ℝ) (price : ℝ → ℝ)
    (hprice : ∃ a b, ∀ u : ℝ, price u = x + u*a + (u^2-1/3)*b)
    (h : ∀ j u, |u| ≤ 1 → HasSt (U.u j) u → G.ofReal (price u) ≤ₐ[2] f j) :
    G.ofReal x ≤ₐ[2] rexpect U.P f := by
  obtain ⟨a,b,hp⟩ := hprice
  let F j := G.ofReal x + G.ofReal a*U.u j + G.ofReal b*((U.u j)^2-1/3)
  apply AlmostLE.trans _ (expect_le U.P (f:=F) (by legal) hf ?_)
  · unfold rexpect F
    rw [reval_add,reval_add,reval_mul,reval_mul,reval_const,HDist.mass_eq,Scale.res_one,one_mul]
    · trop only [U.mean,U.variance]
    all_goals legal
  · intro j
    let u := sts (U.u j)
    have su : HasSt (U.u j) u := has_sts (by trop only [U.bounds j])
    refine AlmostLE.trans ?_ (h j u ((su.abs.le .one).mpr (.of_le (U.bounds j))) su)
    unfold F
    have e : x + a*u + b*(u^2-1/3) ≤ price u := by
      rw [hp u,mul_comm a,mul_comm b]
    shadow_part G.R [su] at e
    exact e

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Arithmetic
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Filter
open scoped Topology

variable {E : WeierstrassCurve ℚ} {L : ℂ → ℂ}

private theorem le_order_of_estimate {r a : ℕ} (h : IsLFunction E L) (ha : analyticOrderAt L 1 = a) :
    Estimate L r → r ≤ a := by
  obtain ⟨g, hg, hne, he⟩ := (h.1.analyticAt 1).analyticOrderAt_eq_natCast.mp ha
  have ht : Tendsto (fun x : ℝ => 1 + (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((show ContinuousAt (fun x : ℝ => 1 + (x : ℂ)) 0 by fun_prop).tendsto)
  have ht' : Tendsto (fun x : ℝ => (a : ℂ) + x * logDeriv g (1 + x)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    simpa [logDeriv] using tendsto_const_nhds (x := (a:ℂ)) |>.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.tendsto 0)).mul
       ((hg.deriv.div hg hne).continuousAt.tendsto.comp ht))

  have hmain : Tendsto (fun x : ℝ => (x : ℂ) * logDeriv L (1 + x)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    refine ht'.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_eventually_nhds.mpr he),
      ht.eventually hg.eventually_analyticAt, ht.eventually (hg.continuousAt.eventually_ne hne)]
      with x hx e d n
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show 0 < x from hx).ne'
    have hpow : ((1+(x:ℂ))-1) ^ a ≠ 0 := by simpa using pow_ne_zero a hx0
    simp only [smul_eq_mul] at e
    rw [(logDeriv_congr_nhds e).self_of_nhds,
      logDeriv_fun_mul (f := fun z : ℂ => (z-1)^a) _ hpow n (by fun_prop) d.differentiableAt,
      logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv]
    field_simp
  have hr : Tendsto (fun x : ℝ => x * (logDeriv L (1+x)).re) (𝓝[>] 0) (𝓝 (a : ℝ)) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hmain
  intro hL
  have : (r : ℝ) ≤ a := le_of_forall_lt_imp_le_of_dense
    (fun c hc => ge_of_tendsto hr (hL c hc |>.mono fun _ hx => hx.le))
  exact_mod_cast this

/-- The Euler product gives a nonzero value. To test the rank bound we
only need independent points at one above the actual order. -/
theorem bounds_of_estimates (hL : IsLFunction E L) (nz : L (1+1) ≠ 0)
    (h : ∀ r : ℕ, 0 < r → (r : Cardinal) ≤ pointRank E → Estimate L r) :
    ∃ a : ℕ, analyticOrderAt L 1 = a ∧ pointRank E ≤ a := by
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ hL.1.analyticAt]
    exact fun e => nz (congrFun e _)
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp htop
  refine ⟨a, ha.symm, ?_⟩
  by_contra! hlt
  have he := h (a+1) (Nat.succ_pos _) (by
    simpa [Cardinal.succ_natCast] using Order.succ_le_of_lt hlt)
  exact (Nat.not_succ_le_self _) (le_order_of_estimate hL ha.symm he)

end OAI.NumberTheory.RankCircuits.HW

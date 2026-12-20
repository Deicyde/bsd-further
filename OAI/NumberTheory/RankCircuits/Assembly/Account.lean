/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Cost

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open Window MeasureTheory

def Return.Accurate (e : Return) (θ : Nat.Primes → ℝ) (X U : ℝ) : Prop :=
  exp (-e.gap) ≤ 2 / exp (U/2+12*X) ∧ e.error θ ≤ 2 / exp (U/2+12*X)

structure Scenario {r} (G : Gear r) (K : ℝ) (S : Scene) (d : Recipe) (U D c : ℝ) : Prop where
  regime : S.Regime d
  length : U ≤ S.X^90
  diagonal : d.N * S.X^10 ≤ D
  target_nonneg : 0 ≤ c
  rank : G.charge - 4*G.g ≤ -2*c
  large : 10^20 * (K + G.charge + G.g) ≤ S.X

namespace Picture

variable {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A)
variable {θ : Nat.Primes → ℝ} {r : ℝ} {G : Gear r} {K D c : ℝ}

private theorem area_pay {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2 / exp (P.U/2+12*P.S.X)) :
    a * P.area ≤ 2*10^10 * P.reserve := by
  have hx := P.S.big
  calc
    _ ≤ (2 / exp (P.U/2+12*P.S.X)) *
          (bank P.S.X ^2 * exp (P.U/2) * P.M^2) :=
        mul_le_mul_of_nonneg_left P.area_le ha |>.trans
          (mul_le_mul_of_nonneg_right hb (by positivity))
    _ ≤ 2*10^10 * (P.M^2/P.S.X^4) := by
      have hx' : 0 < P.S.X := by cash
      unfold bank
      rw [exp_add]
      field_simp
      cash [power_exp hx 12 (r:=12) (by norm_num)]
    _ ≤ _ := by cash [P.reserve_terms]

private theorem stake_pay : P.stake ≤ 10^10 * P.reserve := by
  have h : bank P.S.X ^2 ≤ 10^10 * (P.d.N * P.S.X^9) := by
    cash [P.S.big,P.d.casts] unfold [bank]
  cash [P.stake_le,P.reserve_terms,P.Q_nonneg]

private theorem round_small (g : P.S.Regime P.d)
    (hm : P.M = 20) :
    1 / P.d.N ≤ P.reserve := by
  have h : P.S.X^4 ≤ P.d.N * P.M^2 :=
    (pow_le_pow_right₀ P.S.big (show 4 ≤ 12 by decide)).trans
      (g.enough.trans (by rw [hm]; cash [P.d.casts]))
  refine le_trans ?_ P.reserve_terms.2.2
  rw [div_le_div_iff₀ (by cash [P.d.casts]) (by cash [P.S.big])]
  cash

private theorem core (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = 20) :
    G.charge * (1 + 30 / P.d.N) - P.plan.debit G + width^2 * c * P.M^2 / 2 ≤
      (31*G.charge + 4*G.g) * P.reserve := by
  have hg := G.hg
  have hch := G.charge_nonneg hr
  have he := P.round_small s.regime hm
  have hn := P.d.casts
  rw [Layout.debit, show P.plan.d = P.d by rfl]
  have hmass : 2 ≤ P.plan.mass := by
    rw [P.mass,hm]
    cash [exp_pos (-P.e.gap/2)] unfold [width]
  rw [hm]
  cash only [s.rank,hg,hch,he,hn,hmass] unfold [width]

open Classical

variable {R : Tracks A θ}

private theorem account_raw (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = 20) (ha : P.e.Accurate θ P.S.X P.U)
    (hk : 1 ≤ K) (b : P.plan.Bound G R K) :
    (∑ i, ∑ j, if i=j then 0 else P.pair R i j) + width^2 * c * P.M^2 ≤
      P.S.X/100 * P.reserve := by
  have hr₀ := P.reserve_terms.1
  have hs : (2+P.z) * P.stake ≤ 3*10^10 * P.reserve := by
    cash [P.z_bound,P.stake_pay]
  have hz := P.area_pay P.z_bound.1 ha.1
  have loss : P.e.error θ * P.plan.cover ≤ 8*10^10 * P.reserve := by
    rw [P.cover]
    cash [P.area_pay (show 0 ≤ P.e.error θ from Real.sqrt_nonneg _) ha.2,P.z_bound]
  have hcost : P.plan.cost + P.plan.ret.error θ * P.plan.cover ≤
      (10^15+8*10^10) * P.reserve := by
    rw [show P.plan.ret = P.e by rfl]
    cash [P.cost_le s.regime s.length hm]
  have hb : P.plan.reward R - P.plan.cover + width^2 * c * P.M^2 / 2 ≤
      (31*G.charge + 4*G.g) * P.reserve + K * ((10^15 + 8*10^10)*P.reserve) := by
    unfold Layout.Bound at b
    have h := P.core hr s hm
    rw [show P.d = P.plan.d by rfl] at h
    cash only [b,h,hcost,hk]
  cash only [hb,P.residual R,hs,hz,s.large,hk,G.hg,G.charge_nonneg hr,hr₀]

private theorem spend (s : Scenario G K P.S P.d P.U D c) :
    P.S.X/100 * P.reserve - (width^2*c - P.S.X⁻¹/4) * P.Q - P.S.X⁻¹/4 * P.M^2 ≤ D * P.Q := by
  have hx := P.S.big
  have hq := P.Q_nonneg
  have h₁ : P.S.X/100 * (P.M^2/P.S.X^4) ≤ P.S.X⁻¹/4 * P.M^2 := by
    have hx' : 0 < P.S.X := by cash
    field_simp; cash [one_le_pow₀ (n:=2) hx]
  have hc : P.d.N * P.S.X^10/100 - (width^2*c-P.S.X⁻¹/4) ≤ D := by
    cash [s.target_nonneg,s.diagonal,one_le_mul_of_one_le_of_one_le
      P.d.casts (one_le_pow₀ (n:=10) hx), inv_le_one_of_one_le₀ hx]
  cash unfold [reserve]

theorem account (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = 20) (ha : P.e.Accurate θ P.S.X P.U)
    (hk : 1 ≤ K) (b : Budget G R K) :
    (∑ i, ∑ j, if i=j then 0 else P.pair R i j +
        (P.C i).m * (P.C j).m * (width^2*c - P.S.X⁻¹/4))
    ≤ D * P.Q := by
  let w := width^2*c - P.S.X⁻¹/4
  have e (i j) :
      (if i=j then 0 else P.pair R i j + (P.C i).m * (P.C j).m * (width^2*c-P.S.X⁻¹/4)) =
        (if i=j then 0 else P.pair R i j) + (P.C i).m*(P.C j).m*w -
          (if i=j then (P.C i).m^2*w else 0) := by
    split
    next h => subst j; cash
    · cash
  simp_rw [e]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,← Finset.sum_mul,← Finset.mul_sum]
  cash only [P.account_raw hr s hm ha hk (b P.plan P.legal), P.spend s] unfold [M,Q]

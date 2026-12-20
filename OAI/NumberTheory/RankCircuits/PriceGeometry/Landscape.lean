/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Controls

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot

variable {J : Type} {b : ℝ} {f : Grid J → ℝ}

private lemma lift_vol {S X : Type} [Finite X] [Nonempty X] (N : Layout J X) (j : J) (n : ℕ) :
    vol (((N.pow n).map (Sum.inl : J → J ⊕ S)).Leg (.inl j)) ≤ n * vol (N.Leg j) := by
  refine le_trans (leg_vol_le _ _ (fun x i => N.coord j (x i)) ?_) ?_
  · intro x y e l el
    have : l = j := Sum.inl.inj el
    subst l
    exact fun i => (N.coord_eq_iff ..).mp (congrFun e i)
  · simp [vol, Nat.card_fun, log_pow]

section power
variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k) (site : J → Knot → S)
  [Finite X] [Nonempty X]

private lemma lift_amplify {n : ℕ} (hn : 0 < n) {cap : J → ℝ}
    (hh : Controls p site (fun j => n * cap j) (fun z => n * f z) (n * b))
    (N : Layout J X) (T : X → K)
    (hcap : ∀ j, vol (N.Leg j) ≤ cap j)
    (hf : ∀ z, p.val (N.map (place site z)) T ≤ ↑(f z)) :
    p.val (N.map (place site (fun _ => M))) T ≤ ↑b := by
  have e (z) : (((N.pow n).map Sum.inl).map (sched site z)) =
      (N.map (place site z)).pow n := by
    rw [← Layout.map_comp, Layout.pow, Layout.map_pi]
    rfl
  have aux := hh ((N.pow n).map Sum.inl)
    (fun j => (lift_vol N j n).trans (mul_le_mul_of_nonneg_left (hcap j) (by positivity)))
    (tpow T n) 0 (by
      intro z
      dsimp only
      rw [e, p.val_tpow, zero_add, ← nsmul_eq_mul, WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (hf z) n)
  rw [e, p.val_tpow, zero_add] at aux
  revert aux
  generalize p.val _ T = x
  induction x
  · exact fun _ => bot_le
  rw [← WithBot.coe_nsmul, nsmul_eq_mul, WithBot.coe_le_coe, WithBot.coe_le_coe]
  exact fun h => le_of_mul_le_mul_right (by rwa [mul_comm _ (n:ℝ), mul_comm b]) (by positivity)

end power

end OAI.NumberTheory.RankCircuits.Geo

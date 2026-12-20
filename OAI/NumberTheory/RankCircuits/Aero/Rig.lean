/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Hunt
public import OAI.NumberTheory.RankCircuits.Aero.Gust
public import OAI.NumberTheory.RankCircuits.Aero.Decode

/-! # Block requests for inner sensor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device

open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Inner

variable (d : Inner K L) (i : d.State S)


def drag (z : Sensor K α) (x y : ℝ) : ℝ :=
  z.size * (z.band.a*x + z.band.b*y)

abbrev block (z : Sensor K α) (n : ℕ) :
    Device S.Site ((Fin n → α) → L) where
  X := (Fin n → ℕ) × (Fin n → ℕ)
  loc := pair (S.core z.plus) (S.core z.minus)
  w x := -drag z (weight x.1/i.t) (weight x.2/i.t) - n * d.trim i z
  val x a := brick (d.signal z ∘ a) x.1 x.2
  isScore := by
    let p (j : Fin n → ℕ) := -drag z (weight j/i.t) 0 - n * d.trim i z
    let q (k : Fin n → ℕ) := -drag z 0 (weight k/i.t)
    convert (Layout.isScore_atom _ p).prod (Layout.isScore_atom _ q) using 1
    funext; dsimp [p,q,drag]; ring


lemma mint_block (z : Sensor K α) (n : ℕ) :
    mint (d.market i) (d.block i z n) = repeatBy (Fin n) (d.lens i z) := by
  rw [lens,openSensor,scope,←mint_bonus,repeatBy_mint]
  refine mint_eq (Equiv.arrowProdEquivProdArrow ..).symm
    (fun _ _ _ h j => ⟨fun e => congrFun (h.1 e) j,fun e => congrFun (h.2 e) j⟩) ?_ ?_

  · intro x; ext
    simp [block,brick,cell,Finset.prod_apply,add_comm (Polynomial.C _),
      Polynomial.coeff_X_add_C_pow,mul_comm]
  · intro x
    simp [block,weight,drag,scopeDev,front,rear,Finset.sum_add_distrib,← Finset.mul_sum]

    ring

variable {z : Sensor K α} (M : Mesh)

lemma drag_mono (hz : 0 ≤ z.size) {x y x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    drag z x y ≤ drag z x' y' := by
  have := z.band.pos
  have := z.band.pos'
  unfold drag
  gcongr

lemma packet_upper (hz : 0 ≤ z.size) (o : Pick n) :
    packet (d.market i) d.σ M i.t z o ≤
      repeatBy (Fin n) (d.lens i z) + coin (n * |d.trim i z - ideal i.t z|) := by
  have tn := d.tpos i
  cases o
  · rw [packet_none]
    refine add_nonneg (repeatBy_nn (d.lens_nn i hz)) ?_
    rw [← map_zero coin]
    exact coin_mono (by positivity)
  rename_i o
  rw [packet,wave,post,← mint_block,← mint_bonus,← mint_bonus]
  refine via (le_of (fun x => (x.1.val,x.2.val))
    (fun _ _ _ h => ⟨fun e => congrArg Subtype.val (h.1 e),
      fun e => congrArg Subtype.val (h.2 e)⟩) (fun _ => rfl) ?_)
  intro x

  have hg := (M.step_pos z).le
  have h := drag_mono hz
    ((div_le_iff₀ tn).mpr (batch_le x.1 (mul_nonneg (cutP_nn hg _) tn.le)))
    ((div_le_iff₀ tn).mpr (batch_le x.2 (mul_nonneg (cutM_nn hg _) tn.le)))
  have ha := mul_le_mul_of_nonneg_left (le_abs_self (d.trim i z - ideal i.t z)) (Nat.cast_nonneg (α:=ℝ) n)
  simp [debit_eq,drag,units,tick]
  unfold drag at h
  linear_combination h + ha

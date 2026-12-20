/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Exact.Finite
public import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Rail
public import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Adelic obstruction on integral tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Tensor Arith OAI.NumberTheory.HeckeWeil.T
open scoped Classical

variable {k : ℕ} {H : ExactPrice (Point k) ℚ}
variable {φ : ∀ v : Place ℚ, OAI.NumberTheory.HeckeWeil.T.Coeff v} {t : ℝ} {ht : 0 < t}
local notation "C" v:max => OAI.NumberTheory.HeckeWeil.T.Coeff.tariff (φ v) ht

variable {v : Place ℚ}
variable {X : Type} [Finite X] {L : Layout (Point k) X} {T : X → ℚ}

lemma mass {z : ℤ} (h : ∀ x, v.abv (T x) ≤ 2 ^ z) :
    (C v).mass ((φ v).emb ∘ T) ≤ bit (t * z) + ↑((C v).c * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [Tariff.mass_eq, Nat.card_eq_fintype_card]
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card (C v).c_nonneg
  intro x
  change (C v).charge ‖(φ v).emb (T x)‖ ≤ _
  rw [OAI.NumberTheory.HeckeWeil.T.Coeff.isom]
  refine ((C v).charge_mono (v.abv.nonneg _) (h _)).trans ?_
  rw [Tariff.charge_of_ne _ (by positivity), Real.log_zpow, bit, mul_assoc]
  exact le_rfl

lemma mass_fin (hv : ¬v.IsInf) {z : ℤ} (h : ∀ x, v.abv (T x) ≤ 2 ^ z) :
    (C v).mass ((φ v).emb ∘ T) ≤ bit (t * z) := by
  exact (mass h).trans (by rw [(C v).c_nonarch hv, zero_mul, WithBot.coe_zero, add_zero])

lemma mass_inf (hv : v.IsInf) {d : ℕ} (hd : Nat.card X = 2 ^ (2 * d)) {z : ℤ}
    (h : ∀ x, |T x| ≤ 2 ^ z) :
    (C v).mass ((φ v).emb ∘ T) ≤ bit (t * (z + d)) := by
  have arch (x : ℚ) : v.abv x = (↑|x| : ℝ) := by
    cases v with
    | inf v => change v x = _; simp
    | fin => simp at hv
  refine (mass (z := z) (fun x => by
    rw [arch]
    simpa only [Rat.cast_zpow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (h x))).trans ?_
  have c : (C v).c = t / 2 := ite_eq_left hv
  rw [hd, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, c, bit, bit, ← WithBot.coe_add,
    WithBot.coe_le_coe, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)


local notation "∞₀" => (Place.inf default : Place ℚ)

lemma integral_inf (h : Anchor H) (hi : ∀ x, IsIntegral ℤ (T x)) {a : ℝ}
    (hb : Anchor.Bid H (φ ∞₀) ht L T (a * Real.log 2 - H.real L T)) :
    H.val L T ≤ bit a := by
  by_cases ne : T = 0
  · exact (H.val_eq_bot.mpr ne).le.trans bot_le
  have eq : ↑(H.real L T) = H.val L T := H.rules.coe_real L ne
  rw [← eq, bit, WithBot.coe_le_coe]
  have k := h.balance φ ht L ne hi {∞₀}
    (fun σ => by simp [Subsingleton.elim σ default]) (fun _ => a * Real.log 2 - H.real L T)
    (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb)
  simpa using k

lemma two_places (h : Anchor H) (hi : ∀ x, IsIntegral ℤ (T x)) (hv : ¬v.IsInf) {a b : ℝ}
    (hm : (C ∞₀).mass ((φ ∞₀).emb ∘ T) ≤ bit b)
    (hb : Anchor.Bid H (φ v) ht L T (a * Real.log 2 - H.real L T)) :
    H.val L T ≤ bit (a + b) := by
  by_cases ne : T = 0
  · exact (H.val_eq_bot.mpr ne).le.trans bot_le
  have eq : ↑(H.real L T) = H.val L T := H.rules.coe_real L ne
  have hne : v ≠ ∞₀ := fun e => hv (e.symm ▸ (show (∞₀).IsInf from rfl))
  let c (w : Place ℚ) := if w = v then a * Real.log 2 - H.real L T else b * Real.log 2
  have k := h.balance φ ht L ne hi {v, ∞₀}
    (fun σ => by simp [Subsingleton.elim σ default]) c (by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa [c] using hb
      rw [Finset.mem_singleton.mp hw]
      let s := insert (0 : Point k) L.finite_supp.toFinset
      refine ⟨s, Finset.insert_nonempty .., fun x hx =>
        Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx), Unit, inferInstance,
        fun _ => T, by simp, fun _ => ?_⟩
      simp only [c, ite_eq_right (Ne.symm hne), Nat.card_eq_fintype_card, Fintype.card_unit,
        Nat.cast_one, Real.log_one, mul_zero, sub_zero, WithBot.coe_add, eq]
      exact add_le_add le_rfl hm)
  rw [← eq, bit, WithBot.coe_le_coe, add_mul]
  simp [c, hne, Ne.symm hne] at k
  linarith

end OAI.NumberTheory.HeckeWeil.Flats.Barrier

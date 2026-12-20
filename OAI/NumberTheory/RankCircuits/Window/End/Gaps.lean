/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Average
import Mathlib.Data.Nat.PrimeFin

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real


variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

private lemma near_pi {p : Nat.Primes} {x δ : ℝ} (ht : TraceAngle p x) (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ |cos (2*k*x) - -1| < δ := by
  by_cases h : x = π/2
  · exact ⟨1,zero_lt_one,by simpa [h,mul_div_cancel₀] using hd⟩
  by_contra! h'
  have lower (φ : Angle) : min δ 1 ≤ |(φ + φ).cos - -1| := by
    refine (denseAngle (ht.irrational h)).induction_on
      (p := fun y => min δ 1 ≤ |(y + y).cos - -1|) φ
      (isClosed_le continuous_const
        (((Angle.continuous_cos.comp (continuous_id.add continuous_id)).sub continuous_const).abs)) ?_
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · apply (min_le_right δ 1).trans
      norm_num
    rw [← Angle.coe_nsmul, nsmul_eq_mul, ← Angle.coe_add, Angle.cos_coe,
      ← two_mul, ← mul_assoc]
    exact (min_le_left δ 1).trans (h' n hn)
  have hp := lower (↑(π/2 : ℝ))
  rw [← Angle.coe_add, add_halves, Angle.cos_coe, cos_pi, sub_self, abs_zero] at hp
  exact (lt_min hd zero_lt_one).not_ge hp

lemma CellBound.gap {X U D c : ℝ} {G : ℝ → Prop}
    (h : CellBound S θ X U D c) (hS : Sᶜ.Finite)
    (ht : ∀ p ∈ S, TraceAngle p (θ p)) (hg : ∀ᶠ g in atTop, G g) :
    ∃ g, G g ∧ LayoutBound S θ X U D c g := by
  obtain ⟨T,δ,hδ,ha⟩ := h
  obtain ⟨V,hV⟩ := eventually_atTop.mp hg
  have high : ∀ᶠ p : Nat.Primes in cofinite, max V T < logp p :=
    (finite_logp_le (max V T)).subset fun p h => show logp p ≤ max V T from not_lt.mp h
  obtain ⟨p,hp,hpl⟩ := ((show ∀ᶠ p in cofinite, p ∈ S from hS).and high).exists
  rw [max_lt_iff] at hpl
  obtain ⟨k,hk,hc⟩ := near_pi (ht p hp) hδ
  refine ⟨_, ?_, ha p hp hpl.2 k hk hc⟩
  apply hV
  exact hpl.1.le.trans (le_mul_of_one_le_left (logp_pos p).le
    (by have : (1:ℝ) ≤ k := by exact_mod_cast hk
        linarith))

lemma jitter_le (X : ℝ) : jitter X ≤ exp (-(100*X)) := by
  rw [jitter, exp_neg]
  gcongr
  exact ((Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

lemma jitWeight_le {X : ℝ} (hx : 0 ≤ X) : jitWeight X ≤ exp (-X) := calc
  _ ≤ jitter X ^ 2 := div_le_self (by positivity) (by norm_num)
  _ ≤ exp (-(100*X)) ^ 2 := pow_le_pow_left₀ (jitter_pos _).le (jitter_le _) _
  _ ≤ _ := by rw [sq, ← exp_add]; gcongr; linarith

end OAI.NumberTheory.RankCircuits.Window

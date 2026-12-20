/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Obstruction
public import OAI.NumberTheory.HeckeWeil.Flats.TripSpec
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Frame
public import OAI.NumberTheory.HeckeWeil.T.Exact.Exists

/-!
# Closing barrier for the flats induction

The obstruction uses only the height inequality over ℚ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Arith OAI.NumberTheory.HeckeWeil.T

private lemma save {k n E d m s : ℕ} (h : E ≤ n + d) (pos : 0 < E)
    (l : E * (2 * k * d + 3 * (4 * k + 2)) + (m + k * n) ≤ E * s) :
    ((2 * k * E : ℕ) : ℝ) - s + (E : ℝ)⁻¹ * (m + k * n) ≤ 2 * k * n - 3 * (4 * k + 2) := by
  have hh : E * (2 * k * E) ≤ E * (2 * k * (n + d)) := by gcongr
  rw [inv_mul_eq_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  push_cast
  rify at hh l
  linarith

private lemma acc {k n E z : ℕ} (pos : 0 < E)
    (l : E * (3 * (4 * k + 2)) + k * n ≤ z) :
    3 * (4 * k + 2) ≤ (E : ℝ)⁻¹ * (z - k * n) := by
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rify at l
  linarith

/-- In a dimension with flatness, no cheap trip (already at each scale). -/
theorem no_trip (c : Scale) (flat : Euc.Flat c.k) : ¬c.Trip := by
  have : NeZero c.k := ⟨(Nat.zero_lt_of_lt c.k_lower).ne'⟩
  obtain ⟨H, h⟩ := anchor_exists (E := Point c.k) (K := ℚ) flat
  have pos : 0 < c.E := by oom
  have ht : 0 < (c.E : ℝ)⁻¹ := by positivity
  rintro ⟨n, le, hE, A, _, hn, f, hnear, hf, ha⟩
  apply obstruction hn h T.Coeff.completed ht f hnear hf ha
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast pos)
  · rw [inv_mul_eq_div, div_le_one (by positivity)]
    exact_mod_cast le
  · exact save hE pos (by oom)
  · exact acc pos (by oom)

end OAI.NumberTheory.HeckeWeil.Flats.Barrier

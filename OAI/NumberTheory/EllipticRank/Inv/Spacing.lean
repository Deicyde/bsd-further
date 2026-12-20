/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Inv.Scale
public import OAI.NumberTheory.EllipticRank.Housing.MCash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

/-- Primary internal working scale: e.g. trade rounding, route workload, execution radii. -/
def T : ℕ := s.M ^ s.J

/-- Room for one stabilization layer. -/
def F : ℕ := s.T ^ s.J

/-- Room for `J` layers. -/
def R : ℕ := s.F ^ s.J

theorem H_eq : s.H = (s.R : ℝ)^s.J := by
  simp [H,R,F,T, ← pow_mul, show s.J^4 = s.J*s.J*s.J*s.J by simp [pow_succ]]

/-- Scale chain used by `pay`. -/
theorem grain :
    1000000 ≤ (s.J : ℝ) ∧ (s.J : ℝ) ≤ s.l ∧ (s.l : ℝ) ^ 32 ≤ s.L ∧ s.L ^ 32 ≤ s.G ∧
    (s.G : ℝ) ^ 64 ≤ s.M ∧ (s.M : ℝ) ^ 1000000 ≤ s.T ∧ (s.T : ℝ) ^ 1000000 ≤ s.F ∧
    (s.F : ℝ) ^ 1000000 ≤ s.R ∧ (s.R : ℝ) ^ 1000000 ≤ s.H := by
  have mup {x : ℕ} (hx : 1 ≤ x) : (x : ℝ)^1000000 ≤ ((x ^ s.J : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hx) s.large
  have m : 1 ≤ s.M := by mcash only [s.large, s.J_le, s.l_le, s.L_le, s.G_le]
  have t : 1 ≤ s.T := one_le_pow₀ m
  have f : 1 ≤ s.F := one_le_pow₀ t

  refine ⟨by exact_mod_cast s.large,Nat.cast_le.mpr s.J_le,s.l_le,s.L_le,s.G_le,
    mup m,mup t,mup f,?_⟩
  simpa [H_eq] using mup (show 1 ≤ s.R from one_le_pow₀ f)

theorem H_pos : 0 < s.H := by mcash only [s.grain]
theorem B_pos : 0 < s.B := by mcash only [s.grain, s.B_ge]

end OAI.NumberTheory.EllipticRank.Inv.Scale

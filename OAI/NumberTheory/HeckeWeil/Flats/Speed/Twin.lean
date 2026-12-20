/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Balance
public import OAI.NumberTheory.HeckeWeil.Flats.Scale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

@[oom_inline] abbrev Ticks := Bool → ℕ
/-- All four counters (phase × low/high). -/
@[oom_inline] abbrev Meter := Bool → Ticks

/-- Second-stage Balance with first-stage counters as side information
the test may depend on. -/
abbrev Side (L H m : ℕ) {ι : Type} [Fintype ι] (μ : ι → Meter) (f : ι → ℚ) : Prop :=
  BalanceWith Ticks L H m (fun i => μ i false) (fun i => μ i true false)
    (fun i => μ i true true) f

variable {m n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {μ : ι → Meter} {ν : κ → Meter} {f : ι → ℚ} {g : κ → ℚ}

namespace Side
variable {L H : ℕ}

theorem transfer (h : Side L H m μ f)
    (eq : ∀ t : Meter → ℚ, ∑ j, g j * t (ν j) = ∑ i, f i * t (μ i)) :
    Side L H m ν g :=
  BalanceWith.regroup h fun t => eq fun a => t (a false) (a true false) (a true true)

theorem fixed (h : Balance L H m (fun i => μ i true false) (fun i => μ i true true) f)
    (k : Ticks) (cst : ∀ i, μ i false = k) : Side L H m μ f :=
  BalanceWith.fixed h k cst

theorem sigma {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {t : ∀ i, J i → Meter}
    (h : ∀ i, Side L H m (t i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Side L H n (fun p : Σ i, J i => t p.1 p.2) (fun p => f p.1 p.2) :=
  BalanceWith.sigma h le

end Side

section
variable (c : Scale)
@[oom_hint] def L1 := c.r0 ^ ⌜1000000000⌝
@[oom_hint] def H1 := c.r0 ^ ⌜3000000000⌝
@[oom_hint] def L2 := c.r ^ ⌜1000000000⌝
@[oom_hint] def H2 := c.r ^ ⌜3000000000⌝
@[oom_hint] def boost := c.r ^ ⌜100000⌝
end

/-- Two Balance conditions, with larger allowed loss in the second.
(Larger, for example, because stage-two bounds are calculated with
stage-one keys fixed, before summing these bounds.) -/
structure Twin (c : Scale) (m : ℕ) {ι : Type} [Fintype ι] (μ : ι → Meter)
    (f : ι → ℚ) : Prop where
  first : Balance (L1 c) (H1 c) m (fun i => μ i false false) (fun i => μ i false true) f
  second : Side (L2 c) (H2 c) (boost c * m) μ f

namespace Twin
variable {c : Scale}

theorem transfer (h : Twin c m μ f)
    (eq : ∀ t : Meter → ℚ, ∑ j, g j * t (ν j) = ∑ i, f i * t (μ i)) :
    Twin c m ν g :=
  ⟨h.first.transfer fun t => eq fun a => t (a false false) (a false true),
    h.second.transfer eq⟩

theorem zero : Twin c m μ (fun _ => 0) :=
  ⟨BalanceWith.zero, BalanceWith.zero⟩

theorem pair (hf : Twin c m μ f) (hg : Twin c n ν g) :
    Twin c (m + n) (fun p : ι × κ => μ p.1 + ν p.2) (fun p => f p.1 * g p.2) :=
  ⟨hf.first.pair hg.first, by rw [mul_add]; exact hf.second.pair hg.second⟩

theorem unit [Unique ι] {x : ℚ} (b : |x| ≤ 2 ^ m) (e : Ent (-↑m) x) :
    Twin c m (fun _ : ι => 0) (fun _ => x) :=
  ⟨BalanceWith.unit b (e.mono (by gcongr; oom)),
    (BalanceWith.unit b (e.mono (by gcongr; oom))).mono (by oom)⟩

theorem scalar (h : Twin c m μ f) {x : ℚ}
    (b : |x| ≤ 2 ^ n) (e : Ent (-↑n) x) :
    Twin c (n + m) μ (fun i => x * f i) :=
  ((unit (ι := Unit) b e).pair h).transfer fun _ => by simp [Fintype.sum_prod_type]

theorem sigma {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {t : ∀ i, J i → Meter}
    (h : ∀ i, Twin c m (t i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Twin c n (fun p : Σ i, J i => t p.1 p.2) (fun p => f p.1 p.2) :=
  ⟨BalanceWith.sigma (fun i => (h i).first) le,
    Side.sigma (fun i => (h i).second) <|
      le_trans (by rw [mul_add]; gcongr; oom) (Nat.mul_le_mul_left (boost c) le)⟩

theorem sum {f : κ → ι → ℚ} (h : ∀ j, Twin c m μ (f j))
    (le : Nat.clog 2 (Nat.card κ) + m ≤ n) :
    Twin c n μ (fun i => ∑ j, f j i) :=
  (sigma h le).transfer fun t => by
    rw [Fintype.sum_sigma, Finset.sum_comm (f := fun j i => f j i * t (μ i))]
    simp [Finset.sum_mul]

theorem pi {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {mass : ι → ℕ} {μ : ∀ i, J i → Meter}
    (h : ∀ i, Twin c (mass i) (μ i) (f i))
    [Fintype (∀ i, J i)] :
    Twin c (∑ i, mass i) (fun x : ∀ i, J i => ∑ i, μ i (x i))
      (fun x => ∏ i, f i (x i)) :=
  ⟨by convert Balance.pi fun i => (h i).first <;> simp [Finset.sum_apply],
    by rw [Finset.mul_sum]; convert BalanceWith.pi fun i => (h i).second <;> simp [Finset.sum_apply]⟩

/-- Truncate high aggregate counters (of any of the four kinds). -/
theorem cut (h : Twin c m μ f) (b : ℕ) {z : ℕ}
    (le : z + m ≤ c.r0 ^ ⌜500000000⌝ * (b + 1)) :
    Near z (∑ i, f i) (∑ i, if ∀ p q, μ i p q ≤ b then f i else 0) := by
  have h₀ := h.first.cut (z := z + 1) b (by oom [le]) (by oom [le])
  have h₁ := (h.second.filter (fun t => t false ≤ b ∧ t true ≤ b)).cut (z := z + 1) b
    (by oom [le]) (by oom [le])
  simpa [← ite_and, Bool.forall_bool, and_comm, and_left_comm, and_assoc]
    using h₀.trans (r := z) h₁ (by omega)

end Twin

end OAI.NumberTheory.HeckeWeil.Flats.Speed

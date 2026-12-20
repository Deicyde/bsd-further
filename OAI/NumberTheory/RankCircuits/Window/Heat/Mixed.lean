/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import OAI.NumberTheory.RankCircuits.Window.Heat.Cov

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real


variable (S : Set Nat.Primes)

def mass (d : ℝ) : ℝ := ∑ q ∈ patch S d, weight q

lemma kernel_sub (f g : PPIdx → ℝ) (d : ℝ) :
    kernel S f d - kernel S g d = kernel S (fun q => f q - g q) d := by
  simp [kernel, mul_sub, Finset.sum_sub_distrib]

lemma kernel_mul (f : PPIdx → ℝ) (a d : ℝ) :
    kernel S f d * a = kernel S (fun q => f q * a) d := by
  simp [kernel, Finset.sum_mul, mul_assoc]

lemma kernel_bound {f : PPIdx → ℝ} {d B : ℝ} (h : ∀ q ∈ patch S d, |f q| ≤ B) :
    |kernel S f d| ≤ mass S d * B := by
  rw [mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (weight_pos _).le (tent_nonneg _))]
  exact mul_le_mul (mul_le_of_le_one_right (weight_pos _).le
    ((tent_le _).trans (by linarith [width_lt_half]))) (h q hq) (abs_nonneg _) (weight_pos _).le

lemma int_kernel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → PPIdx → ℝ} (h : ∀ q, Integrable (fun x => f x q) μ) (d : ℝ) :
    ∫ x, kernel S (f x) d ∂μ = kernel S (fun q => ∫ x, f x q ∂μ) d := by
  unfold kernel
  rw [integral_finsetSum _ (fun q _ => (h q).const_mul _)]
  simp_rw [integral_const_mul]

variable (θ : Nat.Primes → ℝ)

def mixed (d a b : ℝ) : ℝ := kernel S (fun q => clipCov (ppAngle θ q) a b) d

lemma mixed_bound (d a b : ℝ) : |mixed S θ d a b| ≤ mass S d * 2 :=
  kernel_bound S (fun _ _ => clipCov_le ..)

lemma K_bound (d : ℝ) : |K S θ d| ≤ mass S d * 2 := by
  apply kernel_bound
  intro q _
  rw [abs_mul, abs_of_pos (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)

@[fun_prop] lemma measurable_mixed (d : ℝ) :
    Measurable fun p : ℝ × ℝ => mixed S θ d p.1 p.2 := by
  unfold mixed kernel
  fun_prop

lemma mixed_local (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, ∀ d ≤ D, ∀ a ≥ r, ∀ b ≥ r, |mixed S θ d a b - K S θ d| ≤ ε := by
  let u := (finite_shift_le (D+1)).toFinset
  let C := ∑ q ∈ u, weight q
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => (weight_pos _).le
  have h : ∀ᶠ t : ℝ × ℝ in atTop, ∀ q ∈ u,
      |clipCov (ppAngle θ q) t.1 t.2 - 2 * cos (ppAngle θ q)| ≤ ε / (C+1) := by
    rw [eventually_all_finset]
    intro q _
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (clipCov_tendsto (ppAngle θ q)) _ (show 0 < ε / (C+1) by
        positivity)).mono (fun _ h => h.le)
  obtain ⟨t,ht⟩ := eventually_atTop.mp h
  refine ⟨max t.1 t.2,fun d hd a ha b hb => ?_⟩
  have hs : patch S d ⊆ u := by
    intro q hq
    unfold u
    rw [Set.Finite.mem_toFinset]
    change shift q ≤ D + 1
    linarith [(abs_le.mp ((mem_patch S).mp hq).2).1]
  rw [mixed, K, kernel_sub]
  refine (kernel_bound S (B := ε / (C+1)) (fun q hq =>
    ht (a,b) ⟨(max_le_iff.mp ha).1,(max_le_iff.mp hb).2⟩ q (hs hq))).trans ?_
  have hm : mass S d ≤ C :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (weight_pos _).le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-- Common bound for the ordinary and clipped kernels. -/
def MixedBound (d B : ℝ) : Prop :=
  |K S θ d| ≤ B ∧ ∀ a b, |mixed S θ d a b| ≤ B

lemma MixedBound.mono {S θ d B B'} (h : MixedBound S θ d B) (hh : B ≤ B') :
    MixedBound S θ d B' :=
  ⟨h.1.trans hh, fun a b => (h.2 a b).trans hh⟩

end OAI.NumberTheory.RankCircuits.Window

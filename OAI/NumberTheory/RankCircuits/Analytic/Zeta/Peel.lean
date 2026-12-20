/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Growth
public import OAI.NumberTheory.HeckeWeil.E1.Hadamard

/-! Peeling zeros on dyadic disks. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Complex Metric Filter Set
open OAI.NumberTheory.HeckeWeil.E1

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

abbrev Spectrum := Root (xi K)

omit [IsGalois ℚ K] in
lemma xi_zero : xi K 0 = pole K := by
  rw [← xi_symm, sub_zero, xi_one]

lemma xi_zero_ne : xi K 0 ≠ 0 := by
  rw [xi_zero]
  exact_mod_cast (pole_positive K).ne'

lemma xi_whole : Entire (xi K) := ⟨xi_entire K, 0, xi_zero_ne K⟩

namespace Spectrum
variable {K} (w : Spectrum K)

abbrev z := w.val

omit [IsGalois ℚ K] in
lemma root : xi K w.z = 0 := w.zero

lemma strip : w.z.re ∈ Ioo (0 : ℝ) 1 := zeros_strip K w.root

lemma ne : w.z ≠ 0 := fun e ↦ (by simpa [e] using w.strip.1)

end Spectrum

def packet (j : ℕ) : Finset (Spectrum K) := (xi_whole K).disk 0 (2^j)

variable {K} in
@[simp] lemma mem_packet {j : ℕ} {w : Spectrum K} :
    w ∈ packet K j ↔ ‖w.z‖ ≤ 2^j := by
  rw [packet, Entire.mem_disk, dist_zero_right, Spectrum.z]

lemma spectrum_finite (j : ℕ) : {w : Spectrum K | ‖w.z‖ ≤ 2^j}.Finite := by
  exact (packet K j).finite_toSet.subset (fun _ hw ↦ mem_packet.mpr hw)

lemma packet_top : Tendsto (packet K) atTop atTop :=
  ((xi_whole K).tendsto_disk 0).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

lemma packet_card : ∃ C : ℝ, 0 < C ∧ ∀ j, ((packet K j).card : ℝ) ≤ C * bill j := by
  obtain ⟨A,hA,h⟩ := growth K
  refine ⟨A + |Real.log (pole K)|, by positivity, fun j ↦ ?_⟩
  let S := packet K j
  obtain ⟨g,hg,eq,_⟩ := (xi_whole K).factor S
  let P (z : ℂ) := ∏ w ∈ S, (z - w.val)
  change ∀ z, xi K z = P z * g z at eq
  have hp := pole_positive K
  have bound : pole K ≤ Real.exp (A * bill j - S.card) := by
    rw [← Real.norm_of_nonneg hp.le, ← Complex.norm_real, ← xi_zero, eq]
    refine norm_le_of_forall_mem_frontier_norm_le (f := fun z ↦ P 0 * g z)
      (U := ball 0 (4 * 2^j)) isBounded_ball (hg.diff.const_mul _).diffContOnCl ?_
      (subset_closure (mem_ball_zero_iff.mpr (by rw [norm_zero]; positivity)))
    rw [frontier_ball _ (by positivity)]
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), norm_mul, ← mul_assoc]
    refine le_trans ?_ (h j z hz.le)
    rw [eq, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold P
    rw [norm_prod, norm_prod, ← mul_one (S.card : ℝ), Real.exp_nat_mul,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w hw ↦ ?_
    rw [zero_sub,norm_neg]
    have hw' : ‖w.val‖ ≤ 2^j := mem_packet.mp hw
    cash [Real.exp_one_lt_d9, norm_sub_norm_le z w.val, norm_nonneg w.val]
  rw [← Real.log_le_iff_le_exp hp] at bound
  change (S.card : ℝ) ≤ _
  cash [one_le_bill j]

lemma countable_spectrum : Countable (Spectrum K) := (xi_whole K).countable

end OAI.NumberTheory.RankCircuits.Zeta

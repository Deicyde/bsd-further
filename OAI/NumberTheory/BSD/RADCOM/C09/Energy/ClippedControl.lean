/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Numeric
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Twirl
public import OAI.NumberTheory.RankCircuits.Window.Heat.Mixed
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Mass
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Uniform approximation of the prime kernel by clipped covariances

Use two short bands, with angular densities obtained by clipping linear
functions on the rotation group. The two possible signs bound the centered
correlation by a constant times the squared norm of the direction, independently
of both thresholds and the distance between bands. Averaging the direction
with a Gaussian gives the clipped kernel. Above the norm of the direction
clipping has no effect, so a single Gaussian tail bounds all the errors.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Window (clip clip_eq_min_max clip_neg clip_neg_left)

/-! ## Clipping a panel -/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

lemma Model.Can.sup {m : Model B G} {I : Band} {P Q : Profile G} {b d : ℝ}
    (hp : m.Can I P b) (hq : m.Can I Q d) : m.Can I (P ⊔ Q) (b+d) := by
  refine ⟨hp.toLocal.sup hq.toLocal, ?_⟩
  rw [EReal.coe_add]
  exact (le_add_of_nonneg_right (m.A_nonneg (hp.toLocal.inf hq.toLocal))).trans
    ((m.A_lattice hp.toLocal hq.toLocal).trans (add_le_add hp.bound hq.bound))

namespace Panel

open Deconvolve

private def axis (u : ℍ) : Tiny :=
  ⟨(32 * ‖u‖)⁻¹ • u, by
    by_cases hu : u = 0
    · simp [hu]
    have h := norm_pos_iff.mpr hu
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith⟩

private lemma axis_eq (u : ℍ) : (4 * (8 * ‖u‖)) • (axis u : ℍ) = u := by
  by_cases hu : u = 0
  · simp [hu]
  have h := norm_pos_iff.mpr hu
  rw [show 4 * (8 * ‖u‖) = 32 * ‖u‖ by ring]
  exact smul_inv_smul₀ (by positivity) _

private def tile (G : QGroup) (I : Band) (b : ℝ) (q : Tiny) :=
  (panel I q q (G := G)).scale (b^2)

private lemma root_tile {I : Band} {b : ℝ} (hb : 0 ≤ b) (q : Tiny)
    {z : Z G} (hz : z ∈ I.strip) :
    root (tile G I b q) z = Real.exp (-z.t/2) * (b + ⟪(z.g : ℍ), (4*b) • (q : ℍ)⟫) := by
  have h := (show (0:ℝ) ≤ 1/2 by norm_num).trans (half_le_lin q.property z.g)
  rw [root_apply, tile, Profile.scale_apply_of_nonneg _ (sq_nonneg _), panel_mem I q q hz,
    weight, angular, div_eq_mul_inv, Z.R, ← Real.exp_neg,
    show Real.exp (-z.t) = Real.exp (-z.t / 2) * Real.exp (-z.t / 2) by
      rw [← Real.exp_add, add_halves]]
  rw [show b^2 * (lin q (point z.g) * lin q (point z.g) *
      (Real.exp (-z.t / 2) * Real.exp (-z.t / 2))) =
        (Real.exp (-z.t / 2) * (b * lin q (point z.g)))^2 by ring,
      Real.sqrt_sq (by positivity), lin_apply, real_inner_smul_right]
  simp only [point]
  ring

private def pole : Tiny := ⟨0, by simp⟩

private def orient (a : ℝ) (u : ℍ) := if a < 0 then -u else u

private lemma orient_norm (a : ℝ) (u : ℍ) : ‖orient a u‖ = ‖u‖ := by
  unfold orient; split <;> simp

private lemma orient_clip (a : ℝ) (u : ℍ) (g : G) :
    clip a ⟪(g : ℍ), u⟫ =
      min (min |a| ‖u‖) (max (-(min |a| ‖u‖)) ⟪(g : ℍ), orient a u⟫) := by
  have h := abs_real_inner_le_norm (g : ℍ) (orient a u)
  rw [QGroup.norm_coe, one_mul, orient_norm, abs_le] at h
  have he : clip a ⟪(g : ℍ), u⟫ = clip |a| ⟪(g : ℍ), orient a u⟫ := by
    unfold orient
    split
    · next ha => rw [abs_of_neg ha, inner_neg_right, clip_neg, clip_neg_left, neg_neg]
    · next ha => rw [abs_of_nonneg (not_lt.mp ha)]
  rw [he, clip_eq_min_max (abs_nonneg _)]
  grind

/-- A clipped quaternion coordinate on an open strip. -/
def clipped (G : QGroup) (I : Band) (a : ℝ) (u : ℍ) : Profile G :=
  let d := min |a| ‖u‖
  root (tile G I (8 * ‖u‖ + d) pole ⊓
    (tile G I (8 * ‖u‖ - d) pole ⊔ tile G I (8 * ‖u‖) (axis (orient a u))))

variable (I : Band) (a : ℝ) (u : ℍ)

lemma clipped_mem {z : Z G} (hz : z ∈ I.strip) :
    clipped G I a u z = Real.exp (-z.t/2) * (8 * ‖u‖ + clip a ⟪(z.g : ℍ), u⟫) := by
  have lo : 0 ≤ 8 * ‖u‖ - min |a| ‖u‖ := by linarith [min_le_right |a| ‖u‖, norm_nonneg u]
  have h : (4 * (8 * ‖u‖)) • (axis (orient a u) : ℍ) = orient a u := by
    simpa only [orient_norm] using axis_eq (orient a u)
  rw [clipped,root_inf,root_sup,Profile.inf_apply,Profile.sup_apply,
    root_tile (b := 8 * ‖u‖ + min |a| ‖u‖) (by positivity) pole hz, root_tile lo pole hz, root_tile (b := 8 * ‖u‖) (by positivity) _ hz,
    h,orient_clip a u z.g]
  simp only [pole,smul_zero,inner_zero_right,add_zero,add_min,add_max,← sub_eq_add_neg,
    mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_max_of_nonneg _ _ (Real.exp_pos _).le]

lemma local_clipped : Local I (clipped G I a u) :=
  ((Local.scale (local_panel I pole pole) _).inf
    ((Local.scale (local_panel I pole pole) _).sup (Local.scale (local_panel I _ _) _))).root

lemma clipped_out {z : Z G} (hz : z ∉ I.strip) : clipped G I a u z = 0 :=
  by_contra fun hn => hz ((local_clipped I a u).supp hn)

theorem can_clipped (m : Model B G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Band, I.ell ≤ step → ∀ (a : ℝ) (u : ℍ),
      m.Can I (square (clipped G I a u)) (C * ‖u‖^2) := by
  obtain ⟨c,hc,h⟩ := can m
  refine ⟨243*c,by positivity,fun I hi a u => ?_⟩
  have d : 0 ≤ min |a| ‖u‖ := by positivity
  have e := min_le_right |a| ‖u‖
  have n := norm_nonneg u
  have piece (q : Tiny) {b : ℝ} (hb : 0 ≤ b) (hl : b ≤ 9 * ‖u‖) :
      m.Can I (tile G I b q) ((9*‖u‖)^2 * c) := by
    apply ((h I hi q q).scale (sq_nonneg b)).mono
    gcongr
  have sq (P : Profile G) : square (root P) = P := by
    ext z; rw [square_apply, root_apply, Real.sq_sqrt (P.nonneg z)]
  rw [clipped,sq]
  refine ((piece _ (by linarith) (by linarith)).inf
    ((piece _ (by linarith) (by linarith)).sup
      (piece _ (by linarith) (by linarith)))).mono ?_
  exact le_of_eq (by ring)

end Panel
end OAI.NumberTheory.BSD.RADCOM.C09.Energy

/-! ## Two-dimensional Gaussian marginals -/

namespace OAI.NumberTheory.RankCircuits.Window

open MeasureTheory ProbabilityTheory Real
open scoped Quaternion RealInnerProductSpace

theorem gaussian_projection :
    ∃ μ : Measure ℍ, IsProbabilityMeasure μ ∧ Integrable (fun u => ‖u‖ ^ 2) μ ∧
      ∀ (g h : ℍ) (θ a b : ℝ), ‖g‖ = 1 → ‖h‖ = 1 → ⟪g,h⟫ = cos θ →
        (∫ u, clip a ⟪g,u⟫ * clip b ⟪h,u⟫ ∂μ) = clipCov θ a b := by
  let D : ℍ → ℍ := fun u => √2 • u
  have mD : Measurable D := by unfold D; fun_prop
  let μ := (stdGaussian ℍ).map D
  have prob : IsProbabilityMeasure μ := by unfold μ D; infer_instance
  refine ⟨μ, prob, ?_, ?_⟩
  · have h : MemLp (id : ℍ → ℍ) 2 (stdGaussian ℍ) := IsGaussian.memLp_two_id
    have i := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    apply (integrable_map_measure (by fun_prop) mD.aemeasurable).mpr
    simpa [Function.comp_def, D, norm_smul, mul_pow] using i.const_mul (2 : ℝ)
  intro g h θ a b hg hh gh
  let P : ℍ → ℝ × ℝ := fun u => (⟪g,u⟫, ⟪h,u⟫)
  have mP : Measurable P := by unfold P; fun_prop
  have law : μ.map P = pair θ := by
    apply char₂_ext
    intro s t
    unfold μ
    rw [pair_char,
      Measure.map_map mP mD, char₂_map (mP.comp mD)]
    calc
      _ = charFun (stdGaussian ℍ) (√2 • (s • g + t • h)) := by
        rw [charFun_apply]
        congr 1
        funext u
        simp only [Function.comp_apply, P, D, phase, real_inner_smul_right, inner_add_right,
          real_inner_comm u g, real_inner_comm u h]
        ring_nf
      _ = _ := by
        have n : ‖√2 • (s • g + t • h)‖ ^ 2 = 2 * (s^2 + t^2 + 2 * cos θ * s * t) := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num),
            norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, gh, norm_smul,
            norm_smul, hg, hh, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
          ring
        rw [charFun_stdGaussian, ← Complex.ofReal_pow, n, Complex.ofReal_exp]
        push_cast
        ring_nf
  exact int_map (show MeasurePreserving P μ (pair θ) from ⟨mP,law⟩)
    (fun z => clip a z.1 * clip b z.2) (by fun_prop)

end OAI.NumberTheory.RankCircuits.Window

/-! ## Haar averages on two bands -/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase} {x a b : ℝ} {u : ℍ} {P Q : Profile G}

def cellBand (x : ℝ) := Band.ofEll x step step_pos step_small

def IsClip {G : QGroup} (P : Profile G) (x a : ℝ) (u : ℍ) : Prop :=
  ∀ z : Z G, P z = (Set.Ioo x (x+step)).indicator
    (fun t => Real.exp (-t/2) * (8 * ‖u‖ + Window.clip a ⟪(z.g : ℍ),u⟫)) z.t

namespace Angular

def cutAt (a : ℝ) (u : ℍ) (g : G) := Window.clip a ⟪(g : ℍ),u⟫

@[fun_prop] lemma continuous_cutAt (a : ℝ) (u : ℍ) :
    Continuous (cutAt (G := G) a u) := by unfold cutAt; fun_prop

def corr (a b : ℝ) (u : ℍ) (g : G) :=
  ∫ y : G, cutAt a u y * cutAt b u (y*g) ∂G.haar

lemma zero_mean (hG : (-1 : ℍ) ∈ G) (a : ℝ) (u : ℍ) :
    ∫ g : G, cutAt a u g ∂G.haar = 0 := by
  let n : G := ⟨-1, hG⟩
  have h (g : G) : cutAt a u (n*g) = -cutAt a u g := by
    simp [n,cutAt,inner_neg_left,Window.clip_neg]
  have he := integral_mul_left_eq_self (μ := G.haar) (cutAt a u) n
  simp only [h,integral_neg] at he
  linarith

lemma haar_product (hG : (-1 : ℍ) ∈ G) (a b : ℝ) (u : ℍ) (g : G) :
    (∫ y : G, (8 * ‖u‖ + cutAt a u y) * (8 * ‖u‖ + cutAt b u (y*g)) ∂G.haar) =
      (8*‖u‖)^2 + corr a b u g := by
  simp_rw [add_mul,mul_add]
  rw [integral_add (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),
    integral_add (integrable_const _) (haar_integrable (by fun_prop)),
    integral_add (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const,
    integral_mul_right_eq_self, zero_mean hG,
    zero_mean hG, sq]
  simp [corr]

def both (x y : ℝ) := Ioo (0:ℝ) step ∩ Ioo (x-y) (x+step-y)

lemma both_length (x y : ℝ) :
    volume.real (both x y) = max (step - |x-y|) 0 := by
  rw [both, Ioo_inter_Ioo, Real.volume_real_Ioo]
  by_cases h : x ≤ y
  · rw [abs_of_nonpos (by linarith : x-y ≤ 0), max_eq_left (by linarith : x-y ≤ 0),
      min_eq_right (by linarith : x+step-y ≤ step)]
    ring_nf
  rw [abs_of_nonneg (by linarith : 0 ≤ x-y), max_eq_right (by linarith : 0 ≤ x-y),
    min_eq_left (by linarith : step ≤ x+step-y)]

def factor (x y : ℝ) := max (step - |x-y|) 0 * Real.exp (-y/2)

lemma clip_overlap (hG : (-1 : ℍ) ∈ G) (hp : IsClip P 0 a u) (hq : IsClip Q x b u) (s : Z G) :
    overlap P Q s = factor x s.t * ((8*‖u‖)^2 + corr a b u s.g) := by
  have h (z : Z G) : z.R * P z * Q (z*s) =
      (both x s.t).indicator (fun _ => Real.exp (-s.t/2)) z.t *
        ((8 * ‖u‖ + cutAt a u z.g) * (8 * ‖u‖ + cutAt b u (z.g*s.g))) := by
    have hm : z.t ∈ both x s.t ↔ z.t ∈ Ioo 0 step ∧ (z*s).t ∈ Ioo x (x+step) := by
      simp only [both,mem_inter_iff,mem_Ioo,Z.t_mul]
      constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁,by linarith,by linarith⟩
    rw [hp, hq, zero_add]
    by_cases hz : z.t ∈ both x s.t
    · obtain ⟨h₁,h₂⟩ := hm.mp hz
      rw [indicator_of_mem hz, indicator_of_mem h₁, indicator_of_mem h₂,
        Z.R,Z.t_mul,Z.g_mul, show -s.t / 2 = z.t + -z.t / 2 + -(z.t + s.t) / 2 by ring,
        Real.exp_add,Real.exp_add]
      unfold cutAt
      ring
    rw [indicator_of_notMem hz,zero_mul]
    rcases not_and_or.mp (mt hm.mpr hz) with h₁|h₂
    · rw [indicator_of_notMem h₁,mul_zero,zero_mul]
    · rw [indicator_of_notMem h₂,mul_zero]
  simp_rw [overlap,h]
  rw [integral_kappa_mul _ (fun g => (8 * ‖u‖ + cutAt a u g) * (8 * ‖u‖ + cutAt b u (g*s.g))),
    integral_indicator (show MeasurableSet (both x s.t) from measurableSet_Ioo.inter measurableSet_Ioo), setIntegral_const,
    smul_eq_mul, both_length, haar_product hG, factor]

end Angular
end OAI.NumberTheory.BSD.RADCOM.C09.Energy

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy.Angular

variable {G : QGroup} {B : EvalBase} {x a b : ℝ} {u : ℍ} {P Q : Profile G}

def Projects (μ : Measure ℍ) : Prop :=
  ∀ (g h : ℍ) (θ a b : ℝ), ‖g‖ = 1 → ‖h‖ = 1 → ⟪g,h⟫ = Real.cos θ →
    (∫ u, Window.clip a ⟪g,u⟫ * Window.clip b ⟪h,u⟫ ∂μ) = Window.clipCov θ a b

variable {μ : Measure ℍ} [IsProbabilityMeasure μ]

lemma re_swap (r s : ℍ) : (r*s).re = (s*r).re := by simp only [Quaternion.re_mul]; ring

lemma inner_value (y g : G) : ⟪(y : ℍ),((y*g : G) : ℍ)⟫ = (g : ℍ).re := by
  rw [real_inner_comm,Quaternion.inner_def,MulMemClass.coe_mul,re_swap,
    ← mul_assoc,← QGroup.inv_coe_eq_star,inv_mul_cancel₀ (QGroup.coe_ne_zero _),one_mul]

lemma corr_integral (hμ : Projects μ) (g : G) {θ : ℝ}
    (ht : (g : ℍ).re = Real.cos θ) (a b : ℝ) :
    (∫ u, corr a b u g ∂μ) = Window.clipCov θ a b := by
  have hi : Integrable (fun z : ℍ × G =>
      cutAt a z.1 z.2 * cutAt b z.1 (z.2*g)) (μ.prod G.haar) :=
    Window.intable_c (by unfold cutAt; fun_prop) _
      (fun z => Window.clip_prod_le a b _ _)
  unfold corr
  rw [integral_integral_swap hi]
  have h (y : G) : (∫ u, cutAt a u y * cutAt b u (y*g) ∂μ) = Window.clipCov θ a b :=
    hμ _ _ θ a b (QGroup.norm_coe y) (QGroup.norm_coe (y*g)) ((inner_value y g).trans ht)
  simp_rw [h]
  simp

lemma corr_meas (a b : ℝ) :
    Measurable (fun z : ℍ × G => corr a b z.1 z.2) := by
  have hm : StronglyMeasurable (fun z : (ℍ × G) × G =>
      cutAt a z.1.1 z.2 * cutAt b z.1.1 (z.2*z.1.2)) :=
    Continuous.stronglyMeasurable (by unfold cutAt; fun_prop)
  exact (StronglyMeasurable.integral_prod_right (ν := G.haar) hm).measurable

section
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {f : X → G}

lemma corr_pair_int (hf : Measurable f) (a b : ℝ) :
    Integrable (fun w : ℍ × X => corr a b w.1 (f w.2)) (μ.prod ν) := by
  apply Window.intable_c
    (((corr_meas a b).comp (measurable_fst.prodMk (hf.comp measurable_snd))).aestronglyMeasurable)
    (|a| * |b|)
  exact fun w => Window.abs_int_le (fun _ => Window.clip_prod_le ..)

lemma corr_average (hμ : Projects μ) (hf : Measurable f) {θ : ℝ}
    (he : ∀ z, (f z : ℍ).re = Real.cos θ) (a b : ℝ) :
    (∫ u, ∫ z, corr a b u (f z) ∂ν ∂μ) = Window.clipCov θ a b := by
  rw [integral_integral_swap (corr_pair_int hf a b)]
  simp_rw [fun z => corr_integral hμ (f z) (he z) a b]
  simp

end

def turn (R : Rotation B G) (p : B.good) (j : ℕ) (z : G × B.Ω p) :=
  z.1 * (R.h p z.2)^j * z.1⁻¹

lemma turn_meas (R : Rotation B G) (p : B.good) (j : ℕ) : Measurable (turn R p j) :=
  (measurable_fst.mul (((R.measurable p).comp measurable_snd).pow_const j)).mul
    measurable_fst.inv

lemma turn_re (R : Rotation B G) (p : B.good) (j : ℕ) (z : G × B.Ω p) :
    (turn R p j z : ℍ).re = ((R.h p z.2 ^ j : G) : ℍ).re := by
  rw [turn, MulMemClass.coe_mul,re_swap, ← MulMemClass.coe_mul,
    inv_mul_cancel_left]

end OAI.NumberTheory.BSD.RADCOM.C09.Energy.Angular

/-! ## Passage from finite prime sums to the kernel -/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

lemma kernel_finite {B : EvalBase} (x : ℝ) (f : Nat.Primes → ℕ → ℝ) :
    ∀ᶠ T : Finset B.good in atTop,
      (∑ p ∈ T, logPrime p * ∑ j ∈ Finset.Icc (1 : ℕ) 2,
        (Window.tent (x - j * logPrime p) * Real.exp (-(j * logPrime p) / 2)) * f p j) =
      Window.kernel B.good (fun i => f i.1 (Window.ppow i)) x := by
  classical
  have hf : {p : B.good | logPrime p ≤ x + Window.width}.Finite :=
    (finite_logPrime_le _).preimage Subtype.val_injective.injOn
  filter_upwards [eventually_ge_atTop hf.toFinset] with T hT
  rw [Window.kernel_eq_sum _ _ _ (T.image Subtype.val ×ˢ Finset.univ)]
  · rw [Finset.sum_product, Finset.sum_image Subtype.val_injective.injOn]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show Finset.Icc (1:ℕ) 2 = {1,2} by decide,
      show (Finset.univ : Finset Bool) = {false,true} by decide]
    simp [Window.weight, Window.shift, Window.ppow, Window.logp, logPrime]
    ring
  · intro q h
    obtain ⟨p, _, e⟩ := Finset.mem_image.mp (Finset.mem_product.mp h).1
    exact e ▸ p.property
  · intro q hq h
    refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨⟨q.1, hq⟩, hT ?_, rfl⟩, Finset.mem_univ _⟩
    rw [Set.Finite.mem_toFinset]
    exact (Window.logp_le_shift q).trans (by linarith [(abs_lt.mp h).1])

end OAI.NumberTheory.BSD.RADCOM.C09.Energy

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

lemma kernel_remainder {S : Set Nat.Primes} (rh : Zeta.RH ℚ) (hS : Sᶜ.Finite)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 1/2 - Window.width ≤ x → ∀ u : ℍ, ∀ m : ℝ,
      (8 * ‖u‖)^2 * Window.kernel S (fun _ => 1) x + m ≤
        (C * ‖u‖^2 + C * ‖u‖^2) + (8 * ‖u‖)^2 * Window.tentMoment *
          (2 + Real.exp (x/2) + Real.exp (-x/2)) →
      (8 * ‖u‖)^2 * Window.kernel S (fun _ => 1) x - m ≤
        (C * ‖u‖^2 + C * ‖u‖^2) + (8 * ‖u‖)^2 * Window.tentMoment *
          (2 + Real.exp (x/2) + Real.exp (-x/2)) →
      |m| ≤ D * ‖u‖^2 := by
  obtain ⟨K,hK,bound⟩ := (HW.kernelFacts rh hS).bound_Z
  refine ⟨2*C + 64*(K + 2*|Window.tentMoment|) + 1, by positivity, ?_⟩
  intro x hx u m hp hn
  have hz := (abs_le.mp (bound x (by linarith [Window.width_lt_half]))).1
  unfold Window.Z at hz
  have z := mul_le_mul_of_nonneg_left hz (sq_nonneg (8 * ‖u‖))
  have t := mul_le_mul_of_nonneg_left (le_abs_self Window.tentMoment) (sq_nonneg (8 * ‖u‖))
  rw [abs_le]
  constructor
  · linear_combination hn + z + 2*t + sq_nonneg ‖u‖
  · linear_combination hp + z + 2*t + sq_nonneg ‖u‖

end OAI.NumberTheory.BSD.RADCOM.C09.Energy

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy.Angular

variable {G : QGroup} {B : EvalBase} {x a b : ℝ} {u : ℍ} {P Q : Profile G}
variable (R : Rotation B G) (T : Finset B.good)

def sample (a b : ℝ) (u : ℍ) (p : B.good) (j : ℕ) : ℝ :=
  ∫ z, corr a b u (turn R p j z) ∂G.haar.prod (B.μ p)

def score (x a b : ℝ) (u : ℍ) : ℝ :=
  ∑ p ∈ T, logPrime p * ∑ j ∈ Finset.Icc (1 : ℕ) 2,
    factor x (j * logPrime p) * sample R a b u p j

lemma score_neg (x a b : ℝ) (u : ℍ) :
    score R T x (-a) b u = -score R T x a b u := by
  simp only [score,sample,corr,cutAt,Window.clip_neg_left,neg_mul,integral_neg,
    mul_neg,Finset.sum_neg_distrib]

lemma score_stable {a' b' : ℝ} (ha : ‖u‖ ≤ a) (hb : ‖u‖ ≤ b)
    (ha' : ‖u‖ ≤ a') (hb' : ‖u‖ ≤ b') :
    score R T x a b u = score R T x a' b' u := by
  have hc (g : G) {t : ℝ} (ht : ‖u‖ ≤ t) : cutAt t u g = ⟪(g : ℍ),u⟫ :=
    Window.clip_of_abs_le ((abs_real_inner_le_norm (g : ℍ) u).trans (by simpa using ht))
  simp only [score,sample,corr,fun g => hc g ha,fun g => hc g hb,fun g => hc g ha',fun g => hc g hb']

lemma sample_add (hG : (-1 : ℍ) ∈ G) (hp : IsClip P 0 a u) (hq : IsClip Q x b u)
    (p : B.good) (j : ℕ) :
    (∫ z, overlap P Q (twist z.1 ((R.α ⟨p,z.2⟩)^j)) ∂G.haar.prod (B.μ p)) =
      factor x (j * logPrime p) * ((8 * ‖u‖)^2 + sample R a b u p j) := by
  have hi : Integrable (fun z => corr a b u (turn R p j z)) (G.haar.prod (B.μ p)) :=
    Window.intable_c (((corr_meas a b).comp
      (measurable_const.prodMk (turn_meas R p j))).aestronglyMeasurable)
      (|a| * |b|) (fun _ => Window.abs_int_le (fun _ => Window.clip_prod_le ..))
  simp only [clip_overlap hG hp hq,t_twist,g_twist,t_pow,g_pow,Rotation.α]
  unfold turn at hi
  rw [integral_const_mul,integral_add (integrable_const _) hi, integral_const,probReal_univ,one_smul]
  rfl

lemma saved_score (hG : (-1 : ℍ) ∈ G) (x : ℝ) :
    ∀ᶠ U : Finset B.good in atTop, ∀ {P Q : Profile G} {a b : ℝ} {u : ℍ},
      IsClip P 0 a u → IsClip Q x b u → saved R U P Q =
      (8*‖u‖)^2 * Window.kernel B.good (fun _ => 1) x + score R U x a b u := by
  filter_upwards [kernel_finite (B := B) x (fun _ _ => 1)] with U h
  intro P Q a b u hp hq
  rw [← h,saved,score, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [avgSave, mul_left_comm, ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sample_add R hG hp hq, factor, Window.tent, show step = Window.width from rfl]
  ring

variable {μ : Measure ℍ} [IsProbabilityMeasure μ]

lemma sample_int (a b : ℝ) (p : B.good) (j : ℕ) :
    Integrable (fun u => sample R a b u p j) μ :=
  (corr_pair_int (ν := G.haar.prod (B.μ p)) (turn_meas R p j) a b).integral_prod_left

lemma score_int (x a b : ℝ) : Integrable (score R T x a b) μ :=
  integrable_finsetSum _ fun p _ => (integrable_finsetSum _ fun j _ =>
    (sample_int (μ := μ) R a b p j).const_mul _).const_mul _

variable {θ : Nat.Primes → ℝ}

def Match (R : Rotation B G) (θ : Nat.Primes → ℝ) : Prop :=
  ∀ (p : B.good) (j : ℕ), j ∈ Finset.Icc (1 : ℕ) 2 →
    ∀ ω, ((R.h p ω ^ j : G) : ℍ).re = Real.cos (j * θ p)

lemma score_eq (hμ : Projects μ) (ht : Match R θ) (x a b : ℝ) :
    ∀ᶠ U : Finset B.good in atTop,
      (∫ u, score R U x a b u ∂μ) = Window.mixed B.good θ x a b := by
  filter_upwards [kernel_finite (B := B) x (fun p j => Window.clipCov (j*θ p) a b)] with U h
  unfold Window.mixed Window.ppAngle
  rw [← h]
  unfold score
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul,integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_const_mul, factor, Window.tent, show step = Window.width from rfl]
      exact congrArg (_ * ·) (corr_average hμ (turn_meas R p j)
        (fun z => (turn_re R p j z).trans (ht p j hj z.2)) a b)
    · exact fun j _ => (sample_int R a b p j).const_mul _
  · exact fun p _ => (integrable_finsetSum _ fun j _ =>
      (sample_int R a b p j).const_mul _).const_mul _

end OAI.NumberTheory.BSD.RADCOM.C09.Energy.Angular

/-! ## A common tail bound -/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy.Angular

variable {μ : Measure ℍ}

lemma trim {D : ℝ} (hd : 0 ≤ D) (hi : Integrable (fun u : ℍ => ‖u‖^2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (f g : ℍ → ℝ), Integrable f μ → Integrable g μ →
      (∀ u, |f u| ≤ D*‖u‖^2) → (∀ u, |g u| ≤ D*‖u‖^2) →
      (∀ u, ‖u‖ ≤ c → f u = g u) →
      |(∫ u, f u ∂μ) - ∫ u, g u ∂μ| ≤ ε := by
  let B (u : ℍ) := 2*D * ‖u‖^2
  let h (c : ℝ) := {u : ℍ | c < ‖u‖}.indicator B
  have hb : Integrable B μ := hi.const_mul _
  have hp (u) : 0 ≤ B u := by unfold B; positivity
  have hm (c : ℝ) : Integrable (h c) μ :=
    hb.indicator (measurableSet_lt measurable_const measurable_norm)
  have ht : Tendsto (fun c => ∫ u, h c u ∂μ) atTop (𝓝 (∫ _ : ℍ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (.of_forall fun c => (hm c).aestronglyMeasurable) ?_ hb ?_
    · exact .of_forall fun c => .of_forall fun u => by
        by_cases hu : c < ‖u‖
        · simp [h,hu,Real.norm_eq_abs,abs_of_nonneg (hp u)]
        · simpa [h,hu] using hp u
    · refine .of_forall fun u => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖u‖] with c hc
      simp [h,not_lt.mpr hc]
  rw [integral_zero] at ht
  obtain ⟨c,hc⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨c,fun f g hf hg bf bg e => ?_⟩
  rw [← integral_sub hf hg]
  refine Window.abs_int_bound (h c) (hm c) (fun u => ?_) hc.le
  by_cases hu : c < ‖u‖
  · rw [show h c u = 2*D*‖u‖^2 from indicator_of_mem (show u ∈ {z : ℍ | c < ‖z‖} from hu) B]
    linarith only [abs_sub (f u) (g u),bf u,bg u]
  · simp [h,hu,e u (not_lt.mp hu)]

lemma approx (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (x c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ≥ c, |Window.mixed S θ x t t - Window.K S θ x| ≤ ε := by
  obtain ⟨r,h⟩ := Window.mixed_local S θ x hε
  exact ⟨max c r, le_max_left .., h x le_rfl _ (le_max_right ..) _ (le_max_right ..)⟩

end OAI.NumberTheory.BSD.RADCOM.C09.Energy.Angular

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase} {P Q : Profile G} {x a b : ℝ} {u : ℍ}
private lemma shift_window (hw : step = Window.width) (x : ℝ) (f : ℝ → ℝ)
    (h : ∀ t, f (x+t) = f x * f t) :
    (∫ t, (Ioo x (x+step)).indicator f t) =
      f x * (∫ t in Ioc 0 Window.width, f t) := by
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, hw,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right Window.width_pos.le),
    ← intervalIntegral.integral_of_le Window.width_pos.le]
  have e := intervalIntegral.integral_comp_add_left (a := 0) (b := Window.width) f x
  rw [add_zero] at e
  simp_rw [← e, h, intervalIntegral.integral_const_mul]

lemma IsClip.moments (hG : (-1 : ℍ) ∈ G) (hw : step = Window.width) (hp : IsClip P x a u) :
    P.mass = Real.exp (-x/2) * (∫ t in Ioc 0 Window.width, Real.exp (-t/2)) * (8 * ‖u‖) ∧
    P.comass = Real.exp (x/2) * (∫ t in Ioc 0 Window.width, Real.exp (t/2)) * (8 * ‖u‖) := by
  let k (g : G) := 8 * ‖u‖ + Angular.cutAt a u g
  have hk : (∫ g, k g ∂G.haar) = 8 * ‖u‖ := by
    unfold k
    rw [integral_add (integrable_const _) (haar_integrable (Angular.continuous_cutAt a u)),
      Angular.zero_mean hG]
    simp
  have h₁ (z : Z G) :
      P z = (Ioo x (x+step)).indicator (fun t => Real.exp (-t/2)) z.t * k z.g := by
    rw [hp z]
    by_cases hz : z.t ∈ Ioo x (x+step) <;> simp [hz, k, Angular.cutAt]
  have h₂ (z : Z G) :
      z.R * P z = (Ioo x (x+step)).indicator (fun t => Real.exp (t/2)) z.t * k z.g := by
    rw [h₁, ← mul_assoc]
    by_cases hz : z.t ∈ Ioo x (x+step)
    · rw [indicator_of_mem hz, indicator_of_mem hz, Z.R, ← Real.exp_add,
        show z.t + -z.t/2 = z.t/2 by ring]
    · simp [hz]
  constructor
  · unfold Profile.mass
    simp_rw [h₁]
    rw [integral_kappa_mul, hk, shift_window hw x (fun t => Real.exp (-t/2)) (by intro t; rw [← Real.exp_add]; congr 1; ring)]
  · unfold Profile.comass
    simp_rw [h₂]
    rw [integral_kappa_mul, hk, shift_window hw x (fun t => Real.exp (t/2)) (by intro t; rw [← Real.exp_add]; congr 1; ring)]

lemma clip_mass_comass (hG : (-1 : ℍ) ∈ G) (hw : step = Window.width)
    (hp : IsClip P 0 a u) (hq : IsClip Q x b u) :
    (P.mass+Q.mass)*(P.comass+Q.comass) =
      (8*‖u‖)^2 * Window.tentMoment * (2+Real.exp (x/2)+Real.exp (-x/2)) := by
  obtain ⟨p,p'⟩ := hp.moments hG hw
  obtain ⟨q,q'⟩ := hq.moments hG hw
  have e : Real.exp (x/2) * Real.exp (-x/2) = 1 := by
    rw [← Real.exp_add, ← add_div, add_neg_cancel, zero_div, Real.exp_zero]
  rw [p,p',q,q',neg_zero,zero_div, Real.exp_zero, Window.tentMoment]
  linear_combination
    (8 * ‖u‖)^2 * (∫ t in Ioc 0 Window.width, Real.exp (t/2)) *
      (∫ t in Ioc 0 Window.width, Real.exp (-t/2)) * e

open Angular

lemma panel_is_clip (x a : ℝ) (u : ℍ) :
    IsClip (Panel.clipped G (cellBand x) a u) x a u := by
  intro z
  by_cases hz : z.t ∈ Ioo x (x+step)
  · rw [indicator_of_mem hz]
    exact Panel.clipped_mem (cellBand x) a u hz
  · rw [indicator_of_notMem hz]
    exact Panel.clipped_out (cellBand x) a u hz

lemma Model.score_bound (m : Model B G) (hG : (-1 : ℍ) ∈ G) (rh : Zeta.RH ℚ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 1/2 - Window.width ≤ x →
      ∀ᶠ T : Finset B.good in atTop, ∀ a b u, |score m.R T x a b u| ≤ D*‖u‖^2 := by
  obtain ⟨C,hC,h⟩ := Panel.can_clipped m
  obtain ⟨D,hD,d⟩ := kernel_remainder rh B.cofinite hC
  refine ⟨D,hD,fun x hx => ?_⟩
  have hg : (cellBand 0).hi ≤ (cellBand x).lo := by
    simp only [cellBand,Band.hi_ofEll,Band.lo_ofEll]
    unfold Window.width at hx
    unfold step
    linarith
  have hl (y : ℝ) : (cellBand y).ell ≤ step := by simp [cellBand]
  filter_upwards [saved_score m.R hG x] with T hT
  intro a b u
  have both (s : ℝ) :
      (8 * ‖u‖)^2 * Window.kernel B.good (fun _ => 1) x + score m.R T x s b u ≤
        (C * ‖u‖^2 + C * ‖u‖^2) + (8 * ‖u‖)^2 * Window.tentMoment *
          (2 + Real.exp (x/2) + Real.exp (-x/2)) := by
    have he := m.saved_bound T (hl 0) (hl x) hg (h _ (hl 0) s u) (h _ (hl x) b u)
    rwa [hT (panel_is_clip 0 s u) (panel_is_clip x b u),
      clip_mass_comass hG rfl (panel_is_clip 0 s u) (panel_is_clip x b u)] at he
  exact d x hx u _ (both a) (by simpa only [score_neg,sub_eq_add_neg] using both (-a))

lemma dead_window (S : Set Nat.Primes) (x : ℝ) (hx : x < 1/2 - Window.width)
    (f : Window.PPIdx → ℝ) : Window.kernel S f x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hv := (Window.half_le_logp i.1).trans (Window.logp_le_shift i)
  rw [Window.tent_eq_zero (show Window.width ≤ |x - Window.shift i| by
    linarith [neg_le_abs (x-Window.shift i)]),mul_zero,zero_mul]

public theorem Model.clipped_control (m : Model B G) (hG : (-1 : ℍ) ∈ G) (rh : Zeta.RH ℚ)
    {θ : Nat.Primes → ℝ} (ht : ∀ (p : B.good) (j : ℕ), j ∈ Finset.Icc (1 : ℕ) 2 →
      ∀ ω, ((m.R.h p ω ^ j : G) : ℍ).re = Real.cos (j * θ p)) :
    (∃ C : ℝ, 0 < C ∧ ∀ d, 0 ≤ d → Window.MixedBound B.good θ d C) ∧
      ∀ ε : ℝ, 0 < ε → ∃ c, ∀ x ≥ 0, ∀ a ≥ c, ∀ b ≥ c,
        |Window.mixed B.good θ x a b - Window.K B.good θ x| ≤ ε := by
  obtain ⟨μ,hμ,hi,hproj⟩ := Window.gaussian_projection
  obtain ⟨D,hD,hbound⟩ := m.score_bound hG rh
  let L := ∫ u, D*‖u‖^2 ∂μ
  have hl : ∀ (x a b : ℝ), 1/2 - Window.width ≤ x →
      |Window.mixed B.good θ x a b| ≤ L := by
    intro x a b hx
    obtain ⟨T,hT,he⟩ := ((hbound x hx).and (score_eq m.R (θ := θ) hproj ht x a b)).exists
    rw [← he]
    exact Window.abs_int_bound _ (hi.const_mul D) (hT a b) le_rfl
  constructor
  · refine ⟨|L|+1,by positivity,fun x hx => ?_⟩
    rcases lt_or_ge x (1/2 - Window.width) with h|h
    · simp only [Window.MixedBound,Window.K,Window.mixed,dead_window B.good x h,abs_zero]
      exact ⟨by positivity,fun _ _ => by positivity⟩
    obtain ⟨t,_,he⟩ := approx B.good θ x 0 zero_lt_one
    have hk : |Window.K B.good θ x| ≤ |Window.mixed B.good θ x t t| +
        |Window.mixed B.good θ x t t - Window.K B.good θ x| := by
      simpa using abs_sub (Window.mixed B.good θ x t t)
        (Window.mixed B.good θ x t t - Window.K B.good θ x)
    constructor
    · linarith only [hk,he,hl x t t h,le_abs_self L]
    · intro a b
      linarith only [hl x a b h,le_abs_self L]
  intro ε hε
  obtain ⟨c,hc⟩ := trim hD.le hi (half_pos hε)
  refine ⟨c,fun x _ a ha b hb => ?_⟩
  rcases lt_or_ge x (1/2 - Window.width) with h|h
  · simpa only [Window.mixed,Window.K,dead_window B.good x h,sub_zero,abs_zero] using hε.le
  obtain ⟨t,htc,he⟩ := approx B.good θ x c (half_pos hε)
  obtain ⟨T,hT,e₁,e₂⟩ := ((hbound x h).and
    ((score_eq m.R (θ := θ) hproj ht x a b).and (score_eq m.R (θ := θ) hproj ht x t t))).exists
  have hh := hc _ _ (score_int m.R T x a b) (score_int m.R T x t t)
    (hT a b) (hT t t) (fun u hu =>
      score_stable m.R T (hu.trans ha) (hu.trans hb) (hu.trans htc) (hu.trans htc))
  rw [e₁,e₂] at hh
  exact (abs_sub_le _ (Window.mixed B.good θ x t t) _).trans
    (by linarith only [he,hh])

end OAI.NumberTheory.BSD.RADCOM.C09.Energy

/-! ## Removing finitely many primes -/

namespace OAI.NumberTheory.RankCircuits.Window

/-- Removing finitely many primes changes only a bounded range of shifts. -/
public lemma mixed_shrink {S V : Set Nat.Primes} {θ φ : Nat.Primes → ℝ}
    (hv : V ⊆ S) (hV : Vᶜ.Finite) (hθ : ∀ p ∈ V, φ p = θ p)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ d, 0 ≤ d → MixedBound S θ d C)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ c, ∀ x ≥ 0, ∀ a ≥ c, ∀ b ≥ c,
      |mixed S θ x a b - K S θ x| ≤ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ d, 0 ≤ d → MixedBound V φ d C) ∧ ∀ ε : ℝ, 0 < ε → ∃ c, ∀ x ≥ 0, ∀ a ≥ c, ∀ b ≥ c,
      |mixed V φ x a b - K V φ x| ≤ ε := by
  obtain ⟨d,hd⟩ := ((hV.prod (finite_univ : (univ : Set Bool).Finite)).image shift).bddAbove
  have same (x : ℝ) (hx : d + 1 < x) :
      K V φ x = K S θ x ∧ ∀ a b, mixed V φ x a b = mixed S θ x a b := by
    have he : patch V x = patch S x := by
      ext q
      rw [mem_patch,mem_patch]
      refine ⟨fun h => ⟨hv h.1,h.2⟩, fun h => ⟨?_,h.2⟩⟩
      by_contra hq
      have : shift q ≤ d := hd ⟨q,⟨hq,mem_univ _⟩,rfl⟩
      linarith [(abs_le.mp h.2).2]
    have ha (q) (hq : q ∈ patch V x) : ppAngle φ q = ppAngle θ q := by
      rw [ppAngle, ppAngle, hθ q.1 ((mem_patch V).mp hq).1]
    constructor
    · unfold K kernel
      rw [← he]
      exact Finset.sum_congr rfl fun q hq => by simp only [ha q hq]
    · intro a b
      unfold mixed kernel
      rw [← he]
      exact Finset.sum_congr rfl fun q hq => by simp only [ha q hq]
  let M := ∑ q ∈ (finite_shift_le (d+2)).toFinset, weight q
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => (weight_pos _).le
  have hm (x : ℝ) (hx : x ≤ d+1) : mass V x ≤ M := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (weight_pos _).le)
    intro q hq
    rw [Set.Finite.mem_toFinset]
    change shift q ≤ d + 2
    linarith [(abs_le.mp ((mem_patch V).mp hq).2).1]
  constructor
  · obtain ⟨C,hC,h⟩ := hp
    refine ⟨C + M*2, by positivity, fun x hx => ?_⟩
    rcases le_or_gt x (d+1) with hx'|hx'
    · apply MixedBound.mono ⟨K_bound .., mixed_bound V φ x⟩
      exact (mul_le_mul_of_nonneg_right (hm x hx') zero_le_two).trans
        (le_add_of_nonneg_left hC.le)
    · obtain ⟨hk,ha⟩ := same x hx'
      simp_rw [MixedBound, hk, ha]
      exact (h x hx).mono (le_add_of_nonneg_right (by positivity))
  intro ε hε
  obtain ⟨c,hc⟩ := ht ε hε
  obtain ⟨r,hr⟩ := mixed_local V φ (d+1) hε
  refine ⟨max c r, fun x hx a ha b hb => ?_⟩
  rcases le_or_gt x (d+1) with hx'|hx'
  · exact hr x hx' a ((max_le_iff.mp ha).2) b ((max_le_iff.mp hb).2)
  · rw [(same x hx').1, (same x hx').2]
    exact hc x hx a ((max_le_iff.mp ha).1) b ((max_le_iff.mp hb).1)

end OAI.NumberTheory.RankCircuits.Window

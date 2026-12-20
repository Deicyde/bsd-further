/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Thin.Spacing
public import OAI.NumberTheory.RankCircuits.Window.Lap.Exponential
public import OAI.NumberTheory.RankCircuits.Window.Random

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real


open Finset (univ)

/-- Pair sum bound on separated layouts. -/
def SepBound (U D : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin (n+1) → ℝ),
    (∀ i, x i ∈ Set.Icc 0 U) → Separated x →
    (∑ p ∈ (univ : Finset (Fin (n+1))).offDiag, F |x p.1 - x p.2|) ≤ D * (n+1)

namespace Thin

open Lap Set
variable {t U : ℝ}

private lemma short_interval (ht : 0 < t) (c : ℝ) :
    (expo t).real (Icc (c-100) (c+100)) ≤ 200 / t := by
  let g := (Icc (c-100) (c+100)).indicator (1 : ℝ → ℝ)
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hp (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => zero_le_one) _
  rw [← integral_indicator_one measurableSet_Icc, int_expo ht, lap, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (exp_pos _).le (hp x))
    hg.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_le_of_le_one_left (hp _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by simp [ht.le]) (mem_Ioi.mp hx).le))
  · refine (integral_mono_measure Measure.restrict_le_self (.of_forall hp) hg).trans ?_
    unfold g
    rw [integral_indicator_one measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith)]
    linarith

private lemma tail (ht : 0 < t) (hu : 0 ≤ U) :
    (expo t).real (Ioi U) = exp (-t⁻¹*U) := by
  have := prob ht
  rw [← integral_indicator_one measurableSet_Ioi,
    int_memory ht (fun _ => 1) ((Ioi U).indicator 1) hu (fun x hx => indicator_of_mem hx _)
      (fun x hx => indicator_of_notMem (not_lt.mpr hx.le) _)]
  simp

variable {n : ℕ}
private abbrev law (n : ℕ) (t : ℝ) := Measure.pi (fun _ : Fin n => expo t)

private def near (i j k : Fin n) (a b : Fin 9) : Set (Fin n → ℝ) :=
  {x | i ≠ j ∧ i ≠ k ∧
    x i ∈ Icc ((a.val*x j+b.val*x k)/((a.val:ℝ)+b.val)-100)
      ((a.val*x j+b.val*x k)/((a.val:ℝ)+b.val)+100)}

private lemma meas_near (i j k : Fin n) (a b : Fin 9) :
    MeasurableSet (near i j k a b) := by
  unfold near
  simp only [Set.ofPred_and,mem_Icc]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))))

attribute [-instance] Fintype.subtypeEq' in
private lemma near_small (ht : 0 < t) (i j k : Fin n) (a b : Fin 9) :
    (law n t).real (near i j k a b) ≤ 200 / t := by
  have := prob ht
  by_cases h : i ≠ j ∧ i ≠ k
  case neg =>
    push Not at h
    have he : near i j k a b = ∅ := eq_empty_of_forall_notMem fun _ hx => hx.2.1 (h hx.1)
    rw [he,measureReal_empty]
    positivity
  let ν := Measure.pi (fun _ : {l : Fin n // ¬ i = l} => expo t)
  let c (w : {l : Fin n // ¬ i = l} → ℝ) :=
    (a.val*w ⟨j,h.1⟩+b.val*w ⟨k,h.2⟩)/((a.val:ℝ)+b.val)
  let E := {z : ℝ × ({l : Fin n // ¬ i = l} → ℝ) | z.1 ∈ Icc (c z.2-100) (c z.2+100)}
  have m : MeasurableSet E := by
    unfold E c
    simp only [mem_Icc, Set.ofPred_and]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have mp := ((measurePreserving_eval (fun _ : {l : Fin n // i = l} => expo t) ⟨i,rfl⟩).prod
    (MeasurePreserving.id ν)).comp (measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin n => expo t) (i = ·))
  have eq : (law n t).real (near i j k a b) = ((expo t).prod ν).real E := by
    rw [measureReal_def, measureReal_def, ← mp.measure_preimage m.nullMeasurableSet]
    congr 2
    ext x
    exact ⟨fun he => he.2.2, fun he => ⟨h.1,h.2,he⟩⟩
  rw [eq, ← integral_indicator_one m, integral_prod_symm _ ((integrable_const 1).indicator m)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)) (integrable_const (200 / t)) ?_).trans
    (by simp)
  exact .of_forall fun w => by
    change ∫ x, (Icc (c w-100) (c w+100)).indicator (1 : ℝ → ℝ) x ∂expo t ≤ _
    rw [integral_indicator_one measurableSet_Icc]
    exact short_interval ht _

private def bad (n : ℕ) (U : ℝ) : Set (Fin n → ℝ) :=
  (⋃ i, {x | U < x i}) ∪
  ⋃ p : Fin n × Fin n × Fin n × Fin 9 × Fin 9, near p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

private lemma meas_bad : MeasurableSet (bad n U) :=
  (MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (by fun_prop)).union
    (MeasurableSet.iUnion fun _ => meas_near ..)

private lemma rare (ht : 0 < t) (hu : 0 ≤ U) :
    (law n t).real (bad n U) ≤ n * exp (-t⁻¹*U) + n^3 * 81 * (200/t) := by
  have := prob ht
  refine (measureReal_union_le ..).trans (add_le_add
    ((measureReal_iUnion_fintype_le _).trans ?_) ((measureReal_iUnion_fintype_le _).trans ?_))
  · refine (Finset.sum_le_sum (g := fun _ => exp (-t⁻¹*U)) fun i _ => ?_).trans (by simp)
    rw [← tail ht hu, measureReal_def, measureReal_def]
    exact le_of_eq (congrArg ENNReal.toReal
      ((measurePreserving_eval (fun _ : Fin n => expo t) i).measure_preimage
        measurableSet_Ioi.nullMeasurableSet))
  · refine (Finset.sum_le_sum (g := fun _ => 200/t) fun _ _ => near_small ht ..).trans ?_
    simp only [Finset.sum_const, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

private lemma good {x : Fin n → ℝ} (h : x ∉ bad n U) (hp : ∀ i, 0 < x i) :
    (∀ i, x i ∈ Icc 0 U) ∧ Separated x := by
  have far (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (a b : Fin 9) :
      100 < |(a.val*x j+b.val*x k)/((a.val:ℝ)+b.val) - x i| := by
    by_contra! hb
    exact h (.inr (mem_iUnion.mpr ⟨(i,j,k,a,b),hij,hik,
      by dsimp; constructor <;> linarith only [abs_le.mp hb]⟩))
  have apart (i j) (hij : i ≠ j) : 100 < |x i - x j| := by
    simpa using far j i i hij.symm hij.symm 1 0
  refine ⟨fun i => ⟨(hp i).le,le_of_not_gt fun hi => h (.inl (mem_iUnion.mpr ⟨i,hi⟩))⟩,
    apart, ?_⟩
  intro i j k hij a b ha hb hab
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  by_cases hi : k = i
  · subst k
    rw [show (a:ℝ)*x i+b*x j-((a:ℝ)+b)*x i = b*(x j-x i) by ring, abs_mul, abs_of_nonneg
      (Nat.cast_nonneg b)]
    exact (by norm_num : (10:ℝ) < 100).trans_le
      ((apart j i hij.symm).le.trans (le_mul_of_one_le_left (abs_nonneg _) hb'))
  by_cases hj : k = j
  · subst k
    rw [show (a:ℝ)*x i+b*x j-((a:ℝ)+b)*x j = a*(x i-x j) by ring, abs_mul, abs_of_nonneg
      (Nat.cast_nonneg a)]
    exact (by norm_num : (10:ℝ) < 100).trans_le
      ((apart i j hij).le.trans (le_mul_of_one_le_left (abs_nonneg _) ha'))
  have f := far k i j hi hj ⟨a,by omega⟩ ⟨b,by omega⟩
  dsimp only at f
  rw [div_sub' (by positivity), abs_div, abs_of_pos (show 0 < (a:ℝ)+b by positivity)] at f
  exact (by norm_num : (10:ℝ) < 100).trans
    (f.trans_le (div_le_self (abs_nonneg _) (by linarith)))

theorem sample (ht : 0 < t) (hu : 0 ≤ U) {D M : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ M)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, 0 ≤ x → |f x| ≤ M)
    (h : SepBound U D f) (n : ℕ) (hn : 0 < n) :
    ∫ x, f x ∂expo t ≤ D / n +
      M * ((n+1:ℝ) * exp (-t⁻¹*U) + (n+1:ℝ)^3 * 81 * (200/t)) := by
  have := prob ht
  let μ := law (n+1) t
  let s : Finset (Fin (n+1) × Fin (n+1)) := univ.offDiag
  let F (p : Fin (n+1) × Fin (n+1)) (x : Fin (n+1) → ℝ) := f |x p.1 - x p.2|
  have hc : (s.card : ℝ) = (n+1:ℝ)*n := by
    rw [show s = Finset.univ.offDiag from rfl, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by nlinarith)]
    push_cast
    ring
  have hi : Integrable (fun z => f |z.1-z.2|) ((expo t).prod (expo t)) :=
    intable_c (by fun_prop) M (fun z => hb _ (abs_nonneg _))
  have mp (p) (hp : p ∈ s) := mp_eval_pair (fun _ : Fin (n+1) => expo t)
    (Finset.mem_offDiag.mp hp).2.2
  have hp (p) (hs : p ∈ s) : Integrable (F p) μ :=
    (mp p hs).integrable_comp_of_integrable hi
  have eq : ∫ x, ∑ p ∈ s, F p x ∂μ = ((n+1:ℝ)*n) * ∫ x, f x ∂expo t := by
    rw [integral_finsetSum s hp, ← hc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hs => ?_
    have he := int_distance ht ht f hi
    rw [show t/(t+t) = 1/2 by field_simp; ring] at he
    exact (int_map (mp p hs) (fun z => f |z.1-z.2|) hi.aestronglyMeasurable).trans
      (he.trans (by ring))
  let B := bad (n+1) U
  have ib : Integrable (B.indicator (1 : (Fin (n+1) → ℝ) → ℝ)) μ :=
    (integrable_const _).indicator meas_bad
  have major (x : Fin (n+1) → ℝ) (hx : ∀ i, 0 < x i) :
      ∑ p ∈ s, F p x ≤ D * (n+1) + ((n+1:ℝ)*n*M) * B.indicator 1 x := by
    by_cases hbad : x ∈ B
    · rw [indicator_of_mem hbad,Pi.one_apply,mul_one]
      refine le_add_of_nonneg_of_le (by positivity)
        ((Finset.sum_le_sum (g := fun _ => M) fun p _ =>
          (le_abs_self (F p x)).trans (hb _ (abs_nonneg _))).trans ?_)
      rw [Finset.sum_const,nsmul_eq_mul,hc]
    rw [indicator_of_notMem hbad,mul_zero,add_zero]
    obtain ⟨hx',hsep⟩ := good hbad hx
    exact h n x hx' hsep
  have hpos : ∀ᵐ x ∂μ, ∀ i, 0 < x i :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin (n+1) => expo t) i).quasiMeasurePreserving.tendsto_ae.eventually (ae_expo t)
  have h' := integral_mono_ae (integrable_finsetSum s hp)
    ((integrable_const _).add (ib.const_mul _)) (hpos.mono major)
  simp only [Pi.add_apply] at h'
  rw [eq, integral_add (integrable_const _) (ib.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul,integral_indicator_one meas_bad] at h'
  apply le_of_mul_le_mul_left _ (show 0 < (n+1:ℝ)*n by positivity)
  refine h'.trans ?_
  rw [mul_add ((n+1:ℝ)*n),show (n+1:ℝ)*n*(D/n) = D*(n+1) by field_simp, ← mul_assoc]
  gcongr
  simpa using rare (n := n+1) ht hu

end Thin
end OAI.NumberTheory.RankCircuits.Window

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Profile
public import OAI.NumberTheory.RankCircuits.Window.Rail.Average

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real


namespace Palette

variable (X : ℝ)

@[fun_prop] lemma meas_payoff (h : ℝ) :
    Measurable (fun x : Two × ℝ × ℝ => payoff X h x.1 x.2.1 x.2.2) := by
  unfold payoff; fun_prop

lemma payoff_bdd (h : ℝ) : ∃ B, ∀ a u v, |payoff X h a u v| ≤ B := by
  have hb := bank_nonneg X
  have hj := jitter_pos X
  have hw := jitWeight_nonneg X
  let b₀ := bank X * 2
  let c₀ := 2*(2*X^4)
  let d₀ := c₀ / jitter X
  refine ⟨(2*2)*(b₀*b₀ + |h| *(c₀*c₀) + jitWeight X*(d₀*d₀)), fun a u v => ?_⟩
  have hc' (s w) : |clip (C X s) w| ≤ c₀ :=
    (clip_le_left ..).trans (by rw [abs_of_nonneg (C_nonneg X _)]; exact C_le X _)
  have hd' (s w) : |clip (C X s / jitter X) w| ≤ d₀ :=
    (clip_le_left ..).trans (by
      rw [abs_of_nonneg (div_nonneg (C_nonneg X _) hj.le)]
      exact div_le_div_of_nonneg_right (C_le X _) hj.le)
  rw [payoff, abs_mul, abs_of_pos (ff_pos _)]
  apply mul_le_mul (ff_le _) _ (abs_nonneg _) (by norm_num)
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_mul]
    gcongr
    · exact abs_b ..
    · exact abs_b ..
    · exact hc' ..
    · exact hc' ..
  · rw [abs_mul, abs_mul, abs_of_nonneg hw]
    gcongr <;> exact hd' ..

lemma int_bankProd :
    ∫ a, fb X a.1 * fb X a.2 ∂two = zCoeff X := by
  rw [integral_prod_mul, zCoeff, bankAvg, sq]

def payMean (h : ℝ) (v : ℝ × ℝ) :=
  ∫ a, payoff X h a v.1 v.2 ∂two

lemma pay_quarter (h u v : ℝ) :
    payMean X h (u,v) + payMean X h (v,-u) = 2 * zCoeff X := by
  obtain ⟨B,hB⟩ := payoff_bdd X h
  have hi u v : Integrable (fun a => payoff X h a u v) two :=
    intable_c (Measurable.aestronglyMeasurable (by fun_prop)) B (fun _ => hB ..)
  have hi' : Integrable (fun a => payoff X h a.swap v (-u)) two :=
    swap.integrable_comp_of_integrable (hi _ _)
  unfold payMean
  dsimp only
  rw [← int_map swap _ (hi v (-u)).aestronglyMeasurable,
    ← integral_add (hi _ _) hi', ← int_bankProd, ← integral_const_mul]
  congr 1
  ext a
  simp only [payoff, ff, Prod.fst_swap, Prod.snd_swap, clip_neg, fb]
  ring

lemma measurable_payMean (h : ℝ) : Measurable (payMean X h) := by
  unfold payMean
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  fun_prop

lemma int_pay (h φ : ℝ) :
    ∫ v, payMean X h v ∂pair φ =
      zCoeff X + h * covAvg X φ 1 + jitWeight X * covAvg X φ (jitter X) := by
  let F (t : ℝ) (a : Two) := ff a * clipCov φ (C X a.1 / t) (C X a.2 / t)
  have eq (a : Two) :
      ∫ v, payoff X h a v.1 v.2 ∂pair φ =
        fb X a.1 * fb X a.2 + h * F 1 a + jitWeight X * F (jitter X) a := by
    unfold payoff F clipCov
    rw [integral_const_mul, integral_add _ ((clip_prod_int _ _).const_mul _),
      integral_add (integrable_const _) ((clip_prod_int _ _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      div_one, div_one]
    · unfold fb ff; ring
    · exact (integrable_const _).add ((clip_prod_int _ _).const_mul _)
  have i₁ : Integrable (fun a => fb X a.1 * fb X a.2) two :=
    (fb_int _).mul_prod (fb_int _)
  have i₂ (t) : Integrable (F t) two := intable_cov ..
  unfold payMean
  rw [integral_integral_swap]
  · simp_rw [eq]
    rw [integral_add _ ((i₂ _).const_mul _), integral_add i₁ ((i₂ 1).const_mul _),
      int_bankProd, integral_const_mul, integral_const_mul]
    · rfl
    · exact i₁.add ((i₂ _).const_mul _)
  · obtain ⟨B,hB⟩ := payoff_bdd X h
    exact intable_c (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry; fun_prop)) B (fun _ => hB ..)

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

lemma mean_reward (R : Tracks S θ) (q : PPIdx) (hq : q.1 ∈ S)
    (ht : TraceAngle q.1 (θ q.1)) (x y i : ℝ) :
    TwinMean law (reward X R q x y i)
      (tent (y-x-shift q) * (zCoeff X + i * covAvg X (ppAngle θ q) 1 +
        jitWeight X * covAvg X (ppAngle θ q) (jitter X))) := by
  let φ := ppAngle θ q
  let h := i
  obtain ⟨B,hB⟩ := payoff_bdd X h
  let lo := max x (y-shift q)
  let hi := min x (y-shift q) + width
  let μ (t : ℝ) := (R.rail q.1 hq).strip (Set.Ioc (t+lo) (t+hi))
  have (t : ℝ) : IsFiniteMeasure (μ t) := by unfold μ; infer_instance
  let F (t : ℝ) (a : Two) (z : RailPoint) :=
    payoff X h
      (atStyle (z.1 - (t+x)) a.1, atStyle (z.1 + shift q - (t+y)) a.2)
      z.2.1 (rot φ z.2).1
  have hF (t) : Integrable (Function.uncurry (F t)) (two.prod (μ t)) :=
    intable_c (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry F; fun_prop)) B (fun _ => hB ..)
  rw [show reward X R q x y i =
      (fun t a => ∫ z, F t a z ∂μ t) by
    funext t a
    rw [reward, Tracks.strip, dite_eq_left hq, stripe,
      add_assoc t (min _ _) width]]
  refine ⟨fun t => (hF t).integral_prod_left, ?_⟩
  have hφ : φ = θ q.1 ∨ φ = 2 * θ q.1 := by
    unfold φ ppAngle ppow; split <;> simp
  rw [← int_pay,
    show tent (y-x-shift q) = max (hi-lo) 0 by
      unfold hi lo tent; congr 1; grind]
  apply ((R.rail q.1 hq).avg ht (measurable_payMean X h)
    (fun _ => abs_int_le (fun _ => hB ..))
    (pay_quarter X h) hφ lo hi).congr
  intro t
  rw [integral_integral_swap (hF t)]
  apply integral_congr_ae
  exact .of_forall fun z => int_map
    ((at_mp (z.1 - (t+x))).prod (at_mp (z.1 + shift q - (t+y))))
    (fun a => payoff X h a z.2.1 (rot φ z.2).1)
    (Measurable.aestronglyMeasurable (by fun_prop))

end Palette

end OAI.NumberTheory.RankCircuits.Window

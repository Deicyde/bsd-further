/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.GradeLimit
public import OAI.NumberTheory.HeckeWeil.EN.HeatAction
public import OAI.NumberTheory.HeckeWeil.AR.Busemann

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter Topology AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

lemma grade_tensor (x : G A) (y : G B) : grade (x ⊗ₑ y) = (x, y) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_grade _) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [gradeApprox, heat_tensor _ _ ht, shift_shift]

lemma grade_pair (g : Gate A B) (h : Gate C D) (x : G (A ×ₑ C)) :
    grade ((g.prod h).act x) = (g.act (grade x).1, h.act (grade x).2) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_grade _)
    (((g.continuous_act.tendsto _).comp (tendsto_grade x).fst_nhds).prodMk_nhds
      ((h.continuous_act.tendsto _).comp (tendsto_grade x).snd_nhds))
  filter_upwards with u
  simp [gradeApprox, heat_act_prod, split_act_prod, Gate.act_shift]

section
variable (x y : G (A ×ₑ B))

lemma grade_dist :
    dist (grade x).1 (grade y).1 ^ 2 + dist (grade x).2 (grade y).2 ^ 2 ≤ dist x y ^ 2 := by
  refine le_of_tendsto' ((((tendsto_grade x).fst_nhds.dist (tendsto_grade y).fst_nhds).pow 2).add
    (((tendsto_grade x).snd_nhds.dist (tendsto_grade y).snd_nhds).pow 2)) ?_
  intro t
  simp only [gradeApprox, dist_shift]
  exact (dist_sq_split ..).trans (pow_le_pow_left₀ dist_nonneg (dist_heat ..) _)

lemma lipschitz_grade : LipschitzWith 1 (grade : G (A ×ₑ B) → _) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
  refine max_le ?_ ?_
  · exact le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (grade_dist x y)) dist_nonneg
  · exact le_of_sq_le_sq
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (grade_dist x y)) dist_nonneg

@[fun_prop] lemma continuous_grade : Continuous (grade : G (A ×ₑ B) → _) :=
  lipschitz_grade.continuous

lemma grade_len :
    len (grade x).1 + len (grade x).2 = len x := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (((axialLen_lipschitz.continuous.tendsto _).comp (tendsto_grade x).fst_nhds).add
    ((axialLen_lipschitz.continuous.tendsto _).comp (tendsto_grade x).snd_nhds))
    tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [gradeApprox, len_shift, G.rate_eq]
  linarith [len_split (heat x t), len_heat x ht]

end

/-! ## Entropy -/

lemma read_size : size (readDir G A B 1) = Real.sqrt A.rate := by
  rw [readDir_apply _ _ _ zero_le_one, size_reading, abs_one, one_mul]

lemma tendsto_entropy (x : G (A ×ₑ B)) :
    Tendsto (fun t => (dist (reading G A B t) x ^ 2 - A.rate * t ^ 2) / (2 * t))
      atTop (𝓝 (entropy x)) := by
  rw [entropy_eq]
  refine (tendsto_rayPair (readDir G A B) x).neg.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [readDir_apply _ _ _ ht, size_sq_reading, ← neg_div, neg_sub]

@[simp] lemma entropy_zero : entropy (0 : G (A ×ₑ B)) = 0 := by
  rw [entropy_eq, rayPair_origin, neg_zero]

lemma entropy_abs (x y : G (A ×ₑ B)) :
    |entropy x - entropy y| ≤ Real.sqrt A.rate * dist x y := by
  rw [entropy_eq, entropy_eq, neg_sub_neg, abs_sub_comm]
  simpa only [read_size] using abs_rayPair_sub (readDir G A B) x y

lemma heat_inequality (x y : G (A ×ₑ B)) {t : ℝ} (ht : 0 ≤ t) :
    dist (heat x t) y ^ 2 ≤
      dist x y ^ 2 + 2 * t * (entropy y - entropy x) + A.rate * t ^ 2 := by
  rw [heat_eq_flow, entropy_eq, entropy_eq, neg_sub_neg]
  simpa only [read_size, mul_pow, Real.sq_sqrt A.rate_nonneg, mul_comm (t ^ 2) A.rate]
    using dist_sq_flow_le (readDir G A B) x y ht

/-- Busemann entropy equals minus quotient length. -/
lemma grade_entropy (x : G (A ×ₑ B)) :
    entropy x = -len (grade x).1 := by
  apply Eq.symm
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (tendsto_entropy x) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [le_div_iff₀ (by positivity), reading, anchor]
    have h := grade_dist (anchor t ⊗ₑ 0) x
    rw [grade_tensor] at h
    dsimp only at h
    rw [anchor, dist_sq_shift, G.rate_eq, len_zero] at h
    linarith [sq_nonneg (dist 0 (grade x).1), sq_nonneg (dist 0 (grade x).2)]
  -- Converse to the contraction bound: choose t large; use heat inequality
  -- for upper bound on heated norm, grade_bound for lower bound.
  · by_contra! hh
    have hp : 0 < entropy x + len (grade x).1 := by linarith
    obtain ⟨t, lt⟩ := exists_gt (dist x 0 ^ 2 / (entropy x + len (grade x).1))
    have ht : 0 ≤ t := le_trans (by positivity) lt.le
    rw [div_lt_iff₀ hp] at lt
    have h := pow_le_pow_left₀ dist_nonneg (grade_bound x ht (anchor (-t)) 0) 2
    rw [dist_sq_tensor, anchor, dist_sq_shift_right, shift_shift] at h
    simp [G.rate_eq] at h
    have g := heat_inequality x 0 ht
    rw [entropy_zero] at g
    nlinarith

@[simp] lemma entropy_tensor (x : G A) (y : G B) :
    entropy (x ⊗ₑ y) = -len x := by
  rw [grade_entropy, grade_tensor]

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

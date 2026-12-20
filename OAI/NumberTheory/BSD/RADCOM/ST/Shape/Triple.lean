/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation
import OAI.NumberTheory.BSD.RADCOM.ST.QScalar
import OAI.NumberTheory.BSD.RADCOM.ST.PNT
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

noncomputable section

open Filter Set Topology MeasureTheory Real
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.ST.Density

local instance : LinearOrder Nat.Primes :=
  inferInstanceAs (LinearOrder {n : ℕ // n.Prime})

private lemma center_grows : Tendsto (fun n : ℕ => 2 * log n) atTop atTop :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)

/-- Each fixed-width log window ending at 2 log n eventually contains
more than any prescribed multiple of n primes. -/
private lemma many {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k*n < (logWindow (2 * log n) (Ioo (-d) 0)).card := by
  have ht := (logDensity_pWeight.tendsto_Ioo (neg_nonpos.mpr hd.le)).comp center_grows
  have hz := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 * k * exp d)
  filter_upwards [eventually_gt_atTop 0, hz.eventually (gt_mem_nhds
    (show 2 * k * exp d * 0 < d/2 by linarith)),
    ht.eventually (lt_mem_nhds (show d/2 < (0 - -d)*1 by linarith))] with n hn hsmall hmass
  let S := logWindow (2 * log n) (Ioo (-d) 0)
  have hn' : 0 < (n : ℝ) := by positivity
  have he : exp (2 * log n - d) = (n : ℝ)^2 / exp d := by
    rw [exp_sub, two_mul, exp_add, exp_log hn', sq]
  have nonneg : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  by_contra! h
  refine hmass.not_ge (le_trans ?_ hsmall.le)
  change ∑ p ∈ S, pWeight p ≤ 2 * k * exp d * (log n / n)
  calc
    _ ≤ ∑ _ ∈ S, 2 * log n / exp (2 * log n - d) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨a,b⟩ := (mem_logWindow bddAbove_Ioo).mp hp
      have hp' := exp_le_exp.mpr (show 2 * log n - d ≤ logPrime p by linarith)
      rw [exp_logPrime] at hp'
      exact div_le_div₀ (by positivity) (by linarith : logPrime p ≤ 2 * log n) (exp_pos _) hp'
    _ ≤ ((k*n:ℕ) : ℝ) * (2 * log n / exp (2 * log n - d)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
    _ = _ := by rw [he, Nat.cast_mul]; field_simp

variable {G : QGroup}

private lemma re_eq {p : Nat.Primes} {z : Z G} {a : ℤ} (ht : z.t = logPrime p)
    (ha : 2 * Real.sqrt p.val * (z.g : ℍ).re = a) :
    (z.g : ℍ).re = (a/2 : ℝ) * exp (-z.t/2) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [← ha, ht, neg_div, exp_neg, logPrime,
    show Real.log p.val / 2 = Real.log p.val * (1/2) by ring,
    ← rpow_def_of_pos hp, ← sqrt_eq_rpow]
  field_simp

private lemma trace_bound {p : Nat.Primes} {z : Z G} {a : ℤ}
    (ha : 2 * Real.sqrt p.val * (z.g : ℍ).re = a) :
    |(a : ℝ)| ≤ 2 * Real.sqrt p.val := by
  rw [← ha, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt p.val)]
  exact mul_le_of_le_one_right (by positivity) (by simpa using qRe_le (z.g : ℍ))

/-- Three nearby phases with the same integral trace in one log window. -/
public lemma triple {H : Subgroup (Z G)}
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, Z.t z = logPrime p ∧
      ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a)
    {d : ℝ} (hd : 0 < d) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, Z.t x < Z.t y ∧ Z.t y < Z.t z ∧
      dist y x < d ∧ dist z x < d ∧
      ∃ c : ℝ,
        (x.g : ℍ).re = c * exp (-x.t/2) ∧
        (y.g : ℍ).re = c * exp (-y.t/2) ∧
        (z.g : ℍ).re = c * exp (-z.t/2) := by
  classical
  obtain ⟨t, -, htfin, htcover⟩ := (isCompact_univ (X := G)).finite_cover_balls (half_pos hd)
  let := htfin.fintype
  have all_good := center_grows.eventually
    (eventually_logWindow (bddBelow_Ioo : BddBelow (Ioo (-d) 0)) h)
  obtain ⟨n,hn,hcard,good⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((many hd (10 * Fintype.card t)).and all_good)).exists
  let S := logWindow (2 * log n) (Ioo (-d) 0)
  have near (p : S) : logPrime p - 2 * log n ∈ Ioo (-d) 0 := (mem_logWindow bddAbove_Ioo).mp p.property
  choose z hz ht hh using (fun p : S => good p p.property)
  choose a ha using hh
  have hcov (i : S) : ∃ g : t, dist (z i).g g.val < d/2 := by
    obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp (htcover (mem_univ (z i).g))
    exact ⟨⟨g,hg⟩,hg'⟩
  choose g hg using hcov
  let code (p : S) := (a p, g p)
  let tags := Finset.Icc (-(2*n:ℤ)) (2*n) ×ˢ (Finset.univ : Finset t)
  have mem (p : S) (_ : p ∈ Finset.univ) : code p ∈ tags := by
    have le := exp_le_exp.mpr (sub_nonpos.mp (near p).2.le)
    rw [exp_logPrime, two_mul, exp_add, exp_log (by positivity : 0 < (n : ℝ)), ← sq] at le
    have bound := (trace_bound (ha p)).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_iff.mpr ⟨by positivity, le⟩) zero_le_two)
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_univ _⟩
    exact_mod_cast abs_le.mp bound
  have size : tags.card * 2 < (Finset.univ : Finset S).card := by
    rw [Finset.card_univ, Fintype.card_coe]
    refine lt_of_le_of_lt ?_ hcard
    rw [show tags.card = (4*n+1)*Fintype.card t by
      simp [tags, Int.card_Icc]; omega]
    nlinarith [Nat.mul_le_mul_right (Fintype.card t) (show 1 ≤ n by omega)]
  obtain ⟨u, -, hit⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to mem size
  -- Take the first three primes with the same trace and the same phase ball.
  let T := Finset.univ.filter (fun i => code i = u)
  let p := T.orderEmbOfFin rfl
  change 2 < T.card at hit
  let i : Fin T.card := ⟨0, by omega⟩
  let j : Fin T.card := ⟨1, by omega⟩
  let k : Fin T.card := ⟨2,hit⟩
  have eq (m) : code (p m) = u := (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl m)).2
  have mono : StrictMono (fun m => (z (p m)).t) := by
    intro i j h
    simp only [ht,logPrime]
    exact log_lt_log (by exact_mod_cast (p i).val.property.pos) (Nat.cast_lt.mpr (p.strictMono h))
  have close (m) : dist (z (p m)) (z (p i)) < d := by
    rw [Z.dist_eq, ht, ht, max_lt_iff, Real.dist_eq, abs_lt]
    have e : g (p m) = g (p i) := congrArg Prod.snd ((eq m).trans (eq i).symm)
    have hi := hg (p i)
    rw [← e] at hi
    constructor
    · obtain ⟨a,b⟩ := near (p i)
      obtain ⟨c,e⟩ := near (p m)
      constructor <;> linarith only [a,b,c,e]
    · exact (dist_triangle_right _ _ (g (p m)).val).trans_lt (by linarith [hg (p m),hi])
  have re (m) : ((z (p m)).g : ℍ).re = (u.1:ℝ)/2 * exp (-(z (p m)).t/2) := by
    rw [← show a (p m) = u.1 from congrArg Prod.fst (eq m)]
    exact re_eq (ht _) (ha _)
  exact ⟨_, hz (p i), _, hz (p j), _, hz (p k), mono (show i < j from Nat.zero_lt_succ 0),
    mono (show j < k from Nat.lt_succ_self 1), close j, close k, _, re i, re j, re k⟩

end OAI.NumberTheory.BSD.RADCOM.ST.Density

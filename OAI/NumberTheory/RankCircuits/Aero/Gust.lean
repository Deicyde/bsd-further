/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Beam
public import OAI.NumberTheory.RankCircuits.Aero.Peak
public import OAI.NumberTheory.RankCircuits.Aero.Plain

/-! # Bounds on coefficients and sensor fees -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Entry log growth witness. -/
structure Gust (v : AbsoluteValue L ℝ) (x : α → L) (g : ℝ) : Prop where
  nn : 0 ≤ g
  le (a) : 2 * max 1 (v (x a)) ≤ Real.exp g

variable {v : AbsoluteValue L ℝ} {x : α → L} {g : ℝ}

lemma Gust.cell_le (h : Gust v x g) (a : α) (j k) :
    v (cell (x a) j k) ≤ Real.exp (g*j) := by
  rw [cell,map_mul,map_pow,mul_comm g,Real.exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h.le a) _)
  rw [mul_pow]
  apply mul_le_mul _ _ (pow_nonneg (v.nonneg _) _) (by positivity)

  · refine le_trans (b := (j.choose k : ℝ)) ?_ (by exact_mod_cast Nat.choose_le_two_pow j k)
    exact v.apply_nat_le_self _
  · exact (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (Nat.sub_le ..))


lemma Gust.brick_le (h : Gust v x g) (a : Fin n → α) {j} {d : ℝ}
    (hj : weight j ≤ d) (k) :
    v (brick (x ∘ a) j k) ≤ Real.exp (g*d) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj h.nn))
  rw [brick,map_prod,weight,Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => h.cell_le ..)


lemma gust_exists {I : Type} [Finite I] [Finite α] (v : AbsoluteValue L ℝ) (x : I → α → L) :
    ∃ g, 0 ≤ g ∧ ∀ i, Gust v (x i) g := by
  let f (p : I × α) := 2 * max 1 (v (x p.1 p.2))
  obtain ⟨c,hc⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 0 c,le_max_left ..,fun i => ⟨le_max_left .., fun a => ?_⟩⟩
  exact (hc (Set.mem_range_self (i,a))).trans ((le_max_right ..).trans (Real.add_one_le_exp _ |>.trans' (by linarith)))


lemma step_zero (q : S.Site) : ∃ d, Scene.Step 0 q d := by
  obtain ⟨a,x,rfl⟩ := Scene.exists_site q
  exact ⟨dist 0 x,by simpa using Scene.Step.apt a 0 x⟩

variable [NumberField K] [Finite α]

def wind (f : α → 𝓞 K) :=
  (gust_exists (NormedField.toAbsoluteValue ℂ) (fun σ : Arch K => fun a => σ (f a))).choose

lemma wind_nn (f : α → 𝓞 K) : 0 ≤ wind f := (gust_exists ..).choose_spec.1

lemma wind_gust (f : α → 𝓞 K) (σ : Arch K) :
    Gust (NormedField.toAbsoluteValue ℂ) (fun a => σ (f a)) (wind f) :=
  (gust_exists _ (fun σ : Arch K => fun a => σ (f a))).choose_spec.2 σ

def Mesh.fees (M : Mesh) : Fees K where
  fee b f := wind f * M.span b f
  nonneg _ _ := mul_nonneg (wind_nn _) (M.span_pos ..).le

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Joint holomorphy of the q-Pochhammer product

Take boundary values in the second variable on a circle about zero.
The product depends holomorphically on the first variable in the sup norm.
The Cauchy integral recovers the interior values from these boundary data.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic

open Set Metric Filter

abbrev Bdy (r : ℝ) := ↥(sphere (0 : ℂ) r)
variable {r : ℝ}

open Classical in
def extBdy (g : C(Bdy r, ℂ)) (z : ℂ) : ℂ :=
  if h : z ∈ sphere 0 r then g ⟨z, h⟩ else 0

lemma extBdy_eq (g : C(Bdy r, ℂ)) {z : ℂ} (hz : z ∈ sphere 0 r) :
    extBdy g z = g ⟨z, hz⟩ := dite_eq_left hz

lemma circleInt_extBdy (hr : 0 ≤ r) (g : C(Bdy r, ℂ)) :
    CircleIntegrable (extBdy g) 0 r := by
  apply ContinuousOn.circleIntegrable hr
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun z ↦ (extBdy_eq g z.property).symm

open circleIntegral in
def bdyCLM (hr : 0 ≤ r) : C(Bdy r, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ circleIntegral (extBdy g) 0 r
      map_add' := by
        intro g h
        rw [← integral_add (circleInt_extBdy hr g) (circleInt_extBdy hr h)]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl
      map_smul' := by
        intro c g
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl }
    (2 * Real.pi * r)
    (fun g ↦ norm_integral_le_of_norm_le_const hr (fun z hz ↦ by
      rw [extBdy_eq _ hz]; exact g.norm_coe_le_norm _))

def denom (r : ℝ) (w : ℂ) : C(Bdy r, ℂ) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(Bdy r, ℂ)) - w • 1

lemma denom_apply (w : ℂ) (z : Bdy r) : denom r w z = z.val - w := by simp [denom]

lemma denom_isUnit {w : ℂ} (hw : w ∈ ball 0 r) : IsUnit (denom r w) := by
  have h (z : Bdy r) : denom r w z ≠ 0 := by
    rw [denom_apply, sub_ne_zero]
    rintro rfl
    exact (mem_ball.1 hw).ne z.property
  refine IsUnit.of_mul_eq_one ⟨_, (denom r w).continuous.inv₀ h⟩ ?_
  exact ContinuousMap.ext fun z ↦ mul_inv_cancel₀ (h z)

lemma inverse_denom_apply {w : ℂ} (hw : w ∈ ball 0 r) (z : Bdy r) :
    Ring.inverse (denom r w) z = (z.val - w)⁻¹ := by
  rw [← denom_apply]
  exact (inv_eq_of_mul_eq_one_right
    (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (denom_isUnit hw)) z)).symm

def reconstruct (hr : 0 ≤ r) (w : ℂ) (g : C(Bdy r, ℂ)) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * bdyCLM hr (Ring.inverse (denom r w) * g)

lemma reconstruct_eq (hr : 0 ≤ r) {w : ℂ} (hw : w ∈ ball 0 r)
    {g : C(Bdy r, ℂ)} {f : ℂ → ℂ} (he : ∀ z : Bdy r, g z = f z.val)
    (hd : DifferentiableOn ℂ f (closedBall 0 r)) :
    reconstruct hr w g = f w := by
  have h : bdyCLM hr (Ring.inverse (denom r w) * g) =
      circleIntegral (fun z ↦ (z - w)⁻¹ • f z) 0 r := by
    refine circleIntegral.integral_congr hr fun z hz ↦ ?_
    rw [extBdy_eq _ hz, ContinuousMap.mul_apply, inverse_denom_apply hw, he, smul_eq_mul]
  rw [reconstruct, h, hd.circleIntegral_sub_inv_smul hw, smul_eq_mul,
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

lemma analytic_prod {A : Type*} [NormedCommRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] [CompleteSpace A]
    {q : ℂ → ℂ} {a : ℂ → A} {x : ℂ} (hq : Differentiable ℂ q)
    (ha : Differentiable ℂ a) (hx : ‖q x‖ < 1) :
    AnalyticAt ℂ (fun z ↦ ∏' n : ℕ, (1 - q z ^ n • a z)) x := by
  obtain ⟨r, hr, hr'⟩ := exists_between hx
  have hr₀ := (norm_nonneg _).trans hr.le
  obtain ⟨C, hC⟩ := exists_gt ‖a x‖
  let K := {z | ‖q z‖ < r} ∩ {z | ‖a z‖ < C}
  have ho : IsOpen K :=
    (isOpen_lt hq.continuous.norm continuous_const).inter
      (isOpen_lt ha.continuous.norm continuous_const)
  have h : HasProdLocallyUniformlyOn (fun n : ℕ ↦ fun z ↦ 1 + -(q z ^ n • a z))
      (fun z ↦ ∏' n : ℕ, (1 - q z ^ n • a z)) K := by
    simp only [sub_eq_add_neg]
    refine ((summable_geometric_of_lt_one hr₀
      hr').mul_right C).hasProdLocallyUniformlyOn_nat_one_add (f := fun n z ↦ -(q z ^ n • a z)) ho
        (.of_forall fun n z hz ↦ ?_) (fun n ↦ (((hq.pow n).smul ha).neg).continuous.continuousOn)
    obtain ⟨hz, hz'⟩ : ‖q z‖ < r ∧ ‖a z‖ < C := hz
    rw [norm_neg, norm_smul, norm_pow]
    gcongr
  refine (TendstoLocallyUniformlyOn.differentiableOn h ?_ ho).analyticAt (ho.mem_nhds ⟨hr,hC⟩)
  exact .of_forall fun s ↦ by
    dsimp
    apply DifferentiableOn.fun_finsetProd
    exact fun n _ ↦ ((differentiable_const (1 : A)).add ((hq.pow n).smul ha).neg).differentiableOn

public theorem analyticAt_pochhammer {q a : ℂ} (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ ∏' n : ℕ, (1 - p.2 * p.1 ^ n)) (q,a) := by
  obtain ⟨r, hr⟩ := exists_gt ‖a‖
  have hr' := (norm_nonneg a).trans hr.le
  have ha : a ∈ ball (0 : ℂ) r := by simpa using hr
  have : Nonempty (Bdy r) := ⟨⟨(r : ℂ), by simp [abs_of_nonneg hr']⟩⟩
  let b : C(Bdy r, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let g (z : ℂ) := ∏' n : ℕ, (1 - z ^ n • b)
  have hg : AnalyticAt ℂ g q :=
    analytic_prod (q := id) (a := fun _ ↦ b) differentiable_id (differentiable_const _) hq
  have hd : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ denom r p.2) (q,a) :=
    analyticAt_const.sub (analyticAt_snd.smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (denom r a) :=
    analyticAt_inverse (denom_isUnit ha).unit
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ reconstruct hr' p.2 (g p.1)) (q,a) :=
    analyticAt_const.mul <| ((bdyCLM hr').analyticAt _).comp
      ((hi.comp_of_eq hd rfl).mul (hg.comp_of_eq analyticAt_fst rfl))
  refine h.congr ?_
  filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds
    (show ‖(q,a).1‖ < 1 from hq), continuousAt_snd (isOpen_ball.mem_nhds ha)]
    with ⟨z,w⟩ hz hw
  change ‖z‖ < 1 at hz
  refine reconstruct_eq hr' hw (f := fun t ↦ ∏' n : ℕ, (1 - t * z ^ n)) ?_ ?_
  · intro t
    have hm : Multipliable (fun n : ℕ ↦ (1 - z ^ n • b)) := by
      apply multipliable_one_add_of_summable (f := fun n : ℕ ↦ -(z ^ n • b))
      simp only [norm_neg, norm_smul, norm_pow]
      exact (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right _
    unfold g
    rw [← ContinuousMap.tprod_apply hm t]
    simp [b, mul_comm]
  · intro t _
    have ht := analytic_prod (q := fun _ ↦ z) (a := id) (x := t)
      (differentiable_const _) differentiable_id hz
    simpa only [smul_eq_mul, mul_comm, id_eq] using
      (ht.differentiableAt.differentiableWithinAt (s := closedBall 0 r))

end OAI.NumberTheory.Transcendence.Analytic

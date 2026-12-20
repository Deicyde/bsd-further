/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Reward
public import OAI.NumberTheory.RankCircuits.Window.Thin.Lift

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real


namespace Palette

variable (X : ℝ)

lemma int_moment {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun a => moment X a g) law ∧
    ∫ a, moment X a g ∂law = bankAvg X * ∫ z in band, g z := by
  have ig : Integrable g (volume.restrict band) := hg.integrableOn_Ioc
  have hi : Integrable (Function.uncurry (fun a z => fb X (atStyle z a) * g z))
      (law.prod (volume.restrict band)) :=
    intable_of_bound _ ((integrable_const (2 * (bank X * 2))).mul_prod ig.abs)
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
      (fun ⟨a,z⟩ => by
        rw [Function.uncurry_apply_pair, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_fb _ _) (abs_nonneg _))
  refine ⟨hi.integral_prod_left, ?_⟩
  unfold moment
  rw [integral_integral_swap hi, ← integral_const_mul]
  congr 1
  ext z
  rw [integral_mul_const, int_map (at_mp z) _ (fb_int X).aestronglyMeasurable]
  rfl

lemma mean_charge (d : ℝ) :
    TwinMean law (fun _ a => charge X d a)
      (zCoeff X * (tentMoment * (exp (d/2) + exp (-d/2)))) := by
  have h (g k : ℝ → ℝ) (hg : Continuous g) (hk : Continuous k) :
      TwinMean law (fun _ a => moment X a.1 g * moment X a.2 k)
        (zCoeff X * ((∫ z in band, g z) * ∫ z in band, k z)) := by
    obtain ⟨ig,vg⟩ := int_moment X hg
    obtain ⟨ik,vk⟩ := int_moment X hk
    refine ⟨fun _ => ig.mul_prod ik, ShiftMean.of_eq (fun _ => ?_)⟩
    rw [integral_prod_mul (fun a => moment X a g) (fun a => moment X a k),
      vg, vk, zCoeff]
    ring
  let g (z : ℝ) := exp (z/2)
  let k (z : ℝ) := exp (-z/2)
  have hg : Continuous g := by unfold g; fun_prop
  have hk : Continuous k := by unfold k; fun_prop
  convert! ((h k g hk hg).mul (exp (d/2))).add ((h g k hg hk).mul (exp (-d/2))) using 1
  unfold tentMoment band g k
  ring

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

lemma mean_cellScore (R : Tracks S θ) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (x y i : ℝ) :
    TwinMean law (cellScore X R x y i) (cellAvg X S θ i (y-x)) := by
  let d := y-x
  have sum := TwinMean.sum (s := patch S d) (fun q hq =>
    (mean_reward X R q ((mem_patch S).mp hq).1
      (ht _ ((mem_patch S).mp hq).1) x y i).mul (weight q))
  convert! sum.sub (mean_charge X d) using 1
  change cellAvg X S θ i d = _
  rw [cellAvg, scalar, angular, Z, mixedAvg, mixedAvg, mul_sub]
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
  congr 1
  simp only [kernel, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  unfold d
  ring

lemma mean_echoScore (R : Tracks S θ) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (ζ g x y i : ℝ) :
    TwinMean law (echoScore X R ζ g x y i)
      (echoAvg X S θ ζ g i (y-x)) := by
  have h := mean_cellScore X R ht
  rw [echoAvg, show g+(y-x) = y-(x-g) by ring, show g-(y-x) = x-(y-g) by ring]
  exact (h x y i).add (((h (x-g) y (ζ*i)).add (h (y-g) x (ζ*i)).swap).mul _)

lemma mean_sortedScore (R : Tracks S θ) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (ζ g x y i : ℝ) :
    TwinMean law (sortedScore X R ζ g x y i)
      (echoAvg X S θ ζ g i |x-y|) := by
  unfold sortedScore
  by_cases h : x < y
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    simpa only [h, ↓reduceIte] using mean_echoScore X R ht ζ g x y i
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]
    simpa only [h, ↓reduceIte] using (mean_echoScore X R ht ζ g y x i).swap

end Palette

lemma LayoutBound.sep {S θ X U D c g}
    (h : LayoutBound S θ X U D c g)
    (ht : ∀ p ∈ S, TraceAngle p (θ p)) :
    SepBound U D (fun d =>
      Palette.echoAvg X S θ 1 g 1 d + (width^2*c - X⁻¹/4)) := by
  obtain ⟨R,hR⟩ := h
  intro n x hx hsep
  exact TwinMean.random (s := (Finset.univ : Finset (Fin (n+1))).offDiag) Prod.fst Prod.snd
    (fun _ hp => (Finset.mem_offDiag.mp hp).2.2)
    (fun p _ =>
      (Palette.mean_sortedScore X R ht 1 g (x p.1) (x p.2) 1).add
        (.const _ (width^2*c - X⁻¹/4)))
    (hR n x hx hsep)

end OAI.NumberTheory.RankCircuits.Window

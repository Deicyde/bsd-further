/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Active
import OAI.NumberTheory.HeckeWeil.AR.Rayed

/-!
# Permanence of literal rays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

variable {H : Hall} {i j k : Slots}

lemma Pattern.addSlope {x : ℝ → H.Pt i} (hx : H.Pattern i x) (c : ℝ) :
    H.Pattern i (fun t => shift (x t) (t*c)) := by
  induction hx with
  | scalar i u =>
    simpa only [mul_add, anchor, shift_shift] using Pattern.scalar (H := H) i (u+c)
  | stack k i _ ih =>
    simp_rw [← H.stack_shift]
    exact .stack k i ih
  | perm e _ ih =>
    simp_rw [← H.perm_shift]
    exact .perm e ih
  | mix g _ ih =>
    simp_rw [← H.mix_shift]
    exact .mix g ih

lemma RowMap.ray {f : H.Pt i → H.Pt j} (hf : RowMap f)
    {x} (hx : IsRay x) : IsRay (fun t => f (x t)) := by
  intro s t hs ht
  rw [hf.dist_eq, hf.dist_eq]
  exact hx hs ht

namespace Literal
variable {x : ℝ → H.Pt i}

lemma perm (hx : H.Literal i x) (e : i ≃ j) :
    H.Literal j (fun t => H.perm e (x t)) := by
  obtain ⟨ray, y, hy, C, h⟩ := hx
  exact ⟨(H.permRow e).ray ray, _, .perm e hy, C,
    fun t ht => (H.dist_perm ..).trans_le (h t ht)⟩

lemma rep (hx : H.Literal i x) (k : Slots) :
    H.Literal (k.prod i) (fun t => H.rep k (x t)) := by
  obtain ⟨ray, y, hy, C, h⟩ := hx
  exact ⟨(H.repRow k).ray ray, _, .stack k i (x := fun _ => y) (fun _ => hy), C,
    fun t ht => ((H.repRow k).dist_eq ..).trans_le (h t ht)⟩

lemma mix (hx : H.Literal i x) (g : i.GLQ) :
    H.Literal i (fun t => H.mix g (x t)) := by
  obtain ⟨ray, y, hy, C, h⟩ := hx
  exact ⟨(H.mixRow g).ray ray, _, .mix g hy, C,
    fun t ht => (H.dist_mix ..).trans_le (h t ht)⟩

lemma of_bounded (hx : H.Literal i x) {y : ℝ → H.Pt i} (hy : IsRay y)
    (D : ℝ) (h : ∀ t, 0 ≤ t → dist (y t) (x t) ≤ D) : H.Literal i y :=
  let ⟨_, u, g, C, f⟩ := hx
  ⟨hy, u, g, D+C, fun t ht => (dist_triangle ..).trans (add_le_add (h t ht) (f t ht))⟩

lemma scalar_shift (hx : H.Literal i x) (c : ℝ) :
    H.Literal i (fun t => shift (x t) (t*c)) := by
  obtain ⟨ray, y, hy, C, h⟩ := hx
  refine ⟨isRay_of_radial (fun t _ s hs hst => ?_), _, hy.addSlope c, C, fun t ht => ?_⟩
  · rw [chord_shift, ray.chord_fraction hs hst, zero_mul, mul_zero, zero_add, ← mul_assoc,
      fraction_mul hs hst]
  · exact (dist_shift ..).trans_le (h t ht)

end Literal

lemma literal_stack (k i : Slots) (x : k → H.Pt i) (u : k → ℝ) :
    H.Literal _ (fun t => H.pack k i (fun a => shift (x a) (t*u a))) := by
  let M := dist (H.pack k i x) (H.pack k i (fun _ => 0))
  refine ⟨?_, _, .stack k i (x := fun a t => anchor (t*u a)) (fun a => .scalar i (u a)),
    M, fun t _ => ?_⟩
  · intro s t hs ht
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    rw [mul_pow, sq_abs, pack, H.dist_stack, H.dist_stack,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [dist_shift_self, mul_pow, sq_abs]
    ring
  · apply le_of_sq_le_sq _ dist_nonneg
    simp [anchor, pack, H.dist_stack, dist_shift]

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall

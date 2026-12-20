/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Swap

/-!
# Paying for lowering all tail columns

Track gain along a trajectory, with small cost per step even for
large powers. Estimate the paired-swap bound using convexity and
rapid decay of volume excess. Use the next volume difference to pay
for the midpoint error.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open Real

noncomputable section

/-- Small tail bound on volume excess before taking powers. -/
@[expose] public def Decay (v : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, -1 ≤ q → (2 + q)^4 * v q ≤ 10^(-8 : ℤ)

namespace Pay

/-- The power is positive and the volume excess decays along the trajectory. -/
private structure Law (m : ℝ) (v k : ℝ → ℝ) : Prop where
  one_le : 1 ≤ m
  nn (q) : 0 ≤ v q
  decay : Decay v
  cv : ConvexOn ℝ Set.univ v
  anti : Antitone v
  step (q d : ℝ) :
    k (q+d) ≤ k q + 0.0002 + 2*m*(v q + v (q+d) - 2*v (q + d/2 + 1000*d^2))

namespace Law

variable {m : ℝ} {v k : ℝ → ℝ} (l : Law m v k)

include l

private lemma slide {q x d : ℝ} (hx : q ≤ x) (hd : 0 ≤ d) :
    v x ≤ v (x+d) + d * v (q-1) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have h := l.cv.slope_mono_adjacent trivial trivial (sub_one_lt x) (lt_add_of_pos_right x hd)
  rw [sub_sub_cancel, div_one, add_sub_cancel_left, le_div_iff₀ hd] at h
  linear_combination h + d * l.anti (sub_le_sub_right hx 1) + d * l.nn x

/-- The second forward difference pays the midpoint error. Increasing the
next step by at most four times the squared step only costs a slide. -/
private lemma pay_step {q d y : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (he : m * d^2 ≤ 4*(1+q)^4) (hy : y ≤ q + 2*d + 4*d^2) :
    k (q+d) + 2*m*(v (q+d) - v y) ≤ k q + 2*m*(v q - v (q+d)) + 0.0004 := by
  have hm := zero_le_one.trans l.one_le
  have mid := l.cv.2 (Set.mem_univ (q+d/2)) (Set.mem_univ (q+2*d))
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  simp only [smul_eq_mul, show 2/3*(q+d/2) + 1/3*(q+2*d) = q+d by ring] at mid
  have err : m * d^2 * v (q-1) ≤ 4 * 0.00000001 := by
    refine (mul_le_mul_of_nonneg_right he (l.nn _)).trans ?_
    have hv := l.decay (q-1) (by linarith)
    rw [show 2+(q-1) = 1+q by ring] at hv
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv.trans (by norm_num)) (by norm_num)
  have h₁ := l.slide (show q ≤ q + d/2 by linarith) (by positivity : 0 ≤ 1000*d^2)
  have h₂ := l.slide (show q ≤ q + 2*d by linarith) (by positivity : 0 ≤ 4*d^2)
  linear_combination l.step q d + 6*m*mid + 4*m*h₁ + 2*m*h₂ + 2*m*l.anti hy + 4008*err

private def strike (b : ℝ) (n : ℕ) : ℝ := b / (n+1) - 1

private lemma ladder {b : ℝ} (hm : m ≤ b^2) (n : ℕ) (hn : n+2 ≤ b) :
    k (strike b 1) ≤ k (strike b (n+1)) +
      2*m*(v (strike b (n+1)) - v (strike b n)) + n * 0.0004 := by
  induction n with
  | zero =>
    have h := l.anti (show strike b 1 ≤ strike b 0 by
      norm_num [strike]; norm_num at hn; linarith)
    simpa using mul_nonneg (show 0 ≤ 2*m by linarith [l.one_le]) (sub_nonneg.mpr h)
  | succ n ih =>
    have hb : 0 < b := lt_of_lt_of_le (by positivity) hn
    let q := strike b (n+1+1)
    let d := b/(((n:ℝ)+1+1)*(n+1+1+1))
    push_cast at hn
    have hq : 0 ≤ q := by unfold q strike; push_cast; rw [sub_nonneg, one_le_div (by positivity)]; linarith
    have he : m * d^2 ≤ 4*(1+q)^4 := by
      rw [show 4*(1+q)^4 = (2*(1+q)^2)^2 by ring]
      apply le_trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by unfold d; positivity)
      rw [show 1+q = b/(n+1+1+1) by unfold q strike; push_cast; ring]
      unfold d; field_simp; linarith
    have eq : q+d = strike b (n+1) := by unfold q d strike; push_cast; field_simp; ring
    have hy : strike b n ≤ q + 2*d + 4*d^2 := by
      have h : 0 ≤ 2*b*(n+1) - (n+2)*(n+3) := by nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n)]
      rw [← sub_nonneg, show q + 2*d + 4*d^2 - strike b n =
          2*b*(2*b*(n+1) - (n+2)*(n+3)) / ((n+1)*(n+2)^2*(n+3)^2) by
        unfold q d strike; push_cast; field_simp; ring]
      positivity
    have h := l.pay_step hq (by unfold d; positivity) he hy
    rw [eq] at h
    rw [Nat.cast_succ]
    linear_combination ih (by linarith) + h

private lemma close : ∃ q, k q + m * v q ≤ k 0 + 0.001 * √m := by
  let n := ⌊√m⌋₊
  let b := (n:ℝ)+2
  have hn : (n:ℝ) ≤ √m := Nat.floor_le (by positivity)
  have hm : m ≤ ((n:ℝ)+1)^2 := (sqrt_le_iff.mp (Nat.lt_floor_add_one _).le).2
  have hs : 1 ≤ √m := by simpa using sqrt_le_sqrt l.one_le
  have hk := l.ladder (b := b) (hm.trans (by unfold b; gcongr; norm_num)) n le_rfl
  rw [show strike b (n+1) = 0 by unfold strike b; push_cast; field_simp; ring,
    show strike b n = ((n:ℝ)+1)⁻¹ by unfold strike b; field_simp; ring] at hk
  have hv : m * v (strike b 1) ≤ 0.00000016 := by
    have a : strike b 1 = (n:ℝ)/2 := by norm_num [strike,b]; ring
    rw [a]
    have e := pow_le_pow_right₀ (show 1 ≤ 2 + (n:ℝ)/2 by linarith) (show 2 ≤ 4 by decide)
    have h := l.decay ((n:ℝ)/2) (by linarith)
    norm_num at h
    exact (mul_le_mul_of_nonneg_right (show m ≤ 16 * (2 + (n:ℝ)/2)^4 by nlinarith)
      (l.nn _)).trans (by linear_combination 16*h)
  have h₁ := l.slide (q := 0) le_rfl (inv_nonneg.mpr (show (0:ℝ) ≤ n+1 by positivity))
  have h₂ := l.decay (-1) le_rfl
  norm_num at h₁ h₂
  have h₃ : m*((n:ℝ)+1)⁻¹ ≤ n+1 := by
    rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0:ℝ) < n+1), ← sq]
  have nn := zero_le_one.trans l.one_le
  refine ⟨strike b 1, ?_⟩
  linear_combination hk + hv + 2*m*h₁ + 2*m*((n:ℝ)+1)⁻¹*h₂ + 0.00000002*h₃ +
    0.00040002*hn + 0.00059998*hs

end Law
end Pay

open OAI.NumberTheory.HeckeWeil T QBox Filter

variable (f : Fare) [Price.ScoreRules] [WidthAPI] [VolAPI]

private lemma replace_tail {A E : Type} [Finite A] [Finite E] [Nonempty A]
    {u : QBox A E} (hu : u.Full) (hw : f.w u = 0)
    (v : QBox A E) (hh : f.h ≤ 0.00001)
    (hd : Decay (fun q => f.w (trail u v q))) (p : A ≃ A)
    (J : Type) [Fintype J] [Nonempty J] :
    let x := u.concat v
    f.gain (u.power J) ((u.perm p).power J) ≤
      f.w ((x.power J).concat ((x.perm p).power J)) - Fintype.card J * f.w x +
        0.002 * √(Fintype.card J) := by
  intro x
  have hm : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have law : Pay.Law (Fintype.card J) (fun q => f.w (trail u v q)) (f.costAt u v J p) := by
    refine ⟨hm, fun q => ?_, hd, f.trail_convex u v hu, f.trail_anti u v hu, fun q d => ?_⟩
    · exact hw.symm.le.trans (f.w_mono hu (le_concat_left ..))
    · refine (f.step_raw u v hu p q d).trans (add_le_add ?_ le_rfl)
      linarith
  obtain ⟨q,hq⟩ := law.close
  have hx := f.bound_bare (J := J) u v hu p q
  rw [hw, sub_zero] at hx
  refine hx.trans (hq.trans ?_)
  have hf : x.Full := hu.concat v
  have hs : 1 ≤ √(Fintype.card J) := by simpa using sqrt_le_sqrt hm
  simp only [costAt, gain, trail_zero]
  rw [w_power _ hf]
  linarith [f.w_tag_le (hf.power J) ((x.perm p).power J)]

/-- The crossed lower bound survives adding a tail of rapid cost decay. -/
public lemma power_pay [Prism.WireAPI] [Gen.GetsRules]
    {E R : Type} [Fintype E] [Nonempty E] [Fintype R] [Nonempty R]
    (v : QBox (R × E × E) E)
    (he : f.h * √(log (Fintype.card E)) = 0.5)
    (hh : f.h ≤ 0.00001)
    (hd : Decay (fun q => f.w (trail ((band E E).repeatOn R) v q))) :
    let x := ((band E E).repeatOn R).concat v
    let y := x.perm ((Equiv.refl R).prodCongr (.prodComm E E))
    ∀ᶠ m : ℕ in atTop, ∀ (J : Type) [Fintype J] [Nonempty J], Fintype.card J = m →
      m * f.w x + 0.1 * √m ≤ f.w ((x.power J).concat (y.power J)) := by
  intro x y
  filter_upwards [f.gain_big_swap E R he] with m hm J _ _ e
  subst m
  have h := (hm J rfl).trans (f.replace_tail
    ((full_band E E).repeatOn _) ((f.w_repeat (full_band ..) _).trans (f.w_band ..))
    v hh hd _ _)
  linarith [sqrt_nonneg (Fintype.card J)]

end
end OAI.NumberTheory.BSD.RADCOM.Sep.Fare

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Gibbs

/-!
# Volume of tagged sums
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter Topology

variable {K : Type} [Field K]

open Gen

variable {C : Tariff K} {r : ℝ}
variable {J : ℝ}

variable {I : Type} {D : I → Type} [∀ i, Finite (D i)]
variable {g : ∀ i, Gen K (D i)}

open Gibbs

namespace Price
variable (P : Price Site C) (r)
variable [Fintype I] {h : Gen K (Σ i, D i)} {x : Plane}

/-- Repeat each branch value once per row. Its soft maximum contributes exactly
the logarithmic cardinality of that branch at the current market width. -/
lemma net_sum [∀ i, Fintype (D i)] [Nonempty (Σ i, D i)] (hg : ∀ i, (g i).Full)
    (hh : h.Full)
    (he : P.hubPrice r h J = soft (width {hub J, cloud r 0, cloud r x} + C.c)
      (fun i => P.hubPrice r (g i) J)) {d : ℝ}
    (hd : d = width {hub J, cloud r 0, cloud r x} - J) (hw : 0 < J + C.c + d) :
    P.net r h J =
      Gibbs.mix (J + C.c + d)
        (fun a : (Σ i, D i) => P.net r (g a.1) J - d * Real.log (Nat.card (D a.1))) +
      d * Real.log (Nat.card (Σ i, D i)) := by
  have e : J + C.c + d = width {hub J, cloud r 0, cloud r x} + C.c := by rw [hd]; ring
  rw [net, rent, sub_eq_iff_eq_add, add_assoc, ← add_mul, add_comm d,
    ← WithBot.coe_eq_coe, ← soft_uniform hw, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_sigma,
    P.hub_coe r hh.tensor_ne_zero, he, ← e]
  refine soft_congr fun i => ?_
  change P.hubPrice r (g i) J = soft (J + C.c + d)
    (fun _ : D i => ↑(P.net r (g i) J - d * Real.log (Nat.card (D i))))
  cases isEmpty_or_nonempty (D i)
  · simp [hubPrice, Subsingleton.elim (g i).tensor 0, P.sc_zero]
  · rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, ← WithBot.coe_add,
        ← Nat.card_eq_fintype_card, ← P.hub_coe r (hg i).tensor_ne_zero]
    unfold net rent
    congr 1
    ring

lemma t_sum (hg : ∀ i, (g i).Full)
    (hh : h.Full)
    (he : ∀ J, P.hubPrice r h J = soft (width {hub J, cloud r 0, cloud r x} + C.c)
      (fun i => P.hubPrice r (g i) J)) :
    P.total r h = (∑ i, P.total r (g i)) +
      |r| * width (insert 0 {x}) / 2 *
        (Nat.card (Σ i, D i) * Real.log (Nat.card (Σ i, D i)) -
         ∑ i, Nat.card (D i) * Real.log (Nat.card (D i))) := by
  cases isEmpty_or_nonempty (Σ i, D i)
  · have hem (i) : IsEmpty (D i) := ⟨fun x => isEmptyElim (⟨i, x⟩ : Σ i, D i)⟩
    simp [total]
  let : ∀ i, Fintype (D i) := fun i => Fintype.ofFinite (D i)
  let d (J) := width {hub J, cloud r 0, cloud r x} - J
  let z := |r| * width (insert 0 {x}) / 2
  have hd : Tendsto d atTop (𝓝 z) := by
    have H := (((dist_cloud_lim r 0).add (dist_cloud_lim r x)).add_const
      (|r| * dist (0 : Plane) x)).div_const 2
    simp only [zero_add] at H
    unfold z
    rw [width_pair]
    refine H.congr fun J => ?_
    unfold d
    rw [width_triangle, dist_cloud, dist_comm (cloud r x) (hub J)]
    ring
  have hw : Tendsto (fun J => J + C.c + d J) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_add hd
  have lim := expansion hw fun a : (Σ i, D i) =>
    (P.net_lim r (hg a.1)).sub (hd.mul_const (Real.log (Nat.card (D a.1))))
  have eq := tendsto_nhds_unique (P.net_lim r hh) <|
    ((lim.add (hd.mul_const (Real.log (Nat.card (Σ i, D i))))).congr' (by
      filter_upwards [hw.eventually (eventually_gt_atTop 0)] with J hJ
      exact (P.net_sum r hg hh (he J) (d := d J) rfl hJ).symm))
  have hn : (Nat.card (Σ i, D i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold total
  rw [eq, mul_add, mul_div_cancel₀ _ hn, Fintype.sum_sigma]
  have collect (i : I) :
      (∑ _ : D i, (P.vol r (g i) - z * Real.log (Nat.card (D i)))) =
      Nat.card (D i) * P.vol r (g i) - z * (Nat.card (D i) * Real.log (Nat.card (D i))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  rw [Finset.sum_congr rfl (fun i _ => collect i), Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold z
  ring

end Price

end OAI.NumberTheory.HeckeWeil.T

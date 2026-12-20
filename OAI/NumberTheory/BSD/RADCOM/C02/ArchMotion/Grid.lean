/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Controls
import all OAI.NumberTheory.RankCircuits.PriceGeometry.Landscape
import all OAI.NumberTheory.RankCircuits.PriceGeometry.Grid

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Motion

open Real OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Geo Knot
open scoped Classical

variable {J : Type}

section Induction

variable {τ P Q cost : ℝ}
    (OK : (Grid J → ℝ) → ℝ → Prop)

private lemma avg_mono (hτ : τ ∈ Set.Ioo 0 1)
    {F G : Grid J → ℝ} (h : F ≤ G) (s : Finset J) :
    avg τ s F ≤ avg τ s G :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hτ.2.le))
    (mul_le_mul_of_nonneg_left (h _) hτ.1.le)

private lemma avg_const (τ a : ℝ) (s : Finset J) :
    avg τ s (fun _ => a) = a := by
  unfold avg
  ring


private lemma induction (hτ : τ ∈ Set.Ioo 0 1) (hPQ : P ≤ Q)
    (base : ∀ F b, F (fun _ => M) ≤ b → OK F b)
    (split : ∀ F j c b, OK (shave τ F j c L) b → OK (shave τ F j c R) b →
      OK F (b + cost))
    (n : ℕ) (s : Finset J) :
    ∀ F : Grid J → ℝ, (∀ z, F z ≤ Q) → ∀ b, P ≤ b → avg τ s F ≤ b →
      OK F (b + s.card * ((Q-P)/2^n + n*cost)) := by
  induction s using Finset.induction with
  | empty =>
    intro F _ b _ h
    have emp k : pt ∅ k = (fun _ : J => M) := by funext; simp [pt]
    rw [avg, emp, emp, ← add_mul, sub_add_cancel, one_mul] at h
    simpa using base F b h
  | @insert j s hj ih =>
    intro F hF b hPb hB
    let err := s.card * ((Q-P)/2^n + n*cost)
    suffices aux : ∀ (k : ℕ) (G : Grid J → ℝ), (∀ z, G z ≤ Q) →
        avg τ (insert j s) G ≤ b → ∀ d : ℝ, 0 ≤ d → avg τ s G ≤ b + d →
        OK G (b + d / 2^k + k*cost + err) by
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      have h : avg τ s F ≤ b + (Q-P) :=
        (avg_mono hτ hF s).trans (by rw [avg_const]; linarith only [hPb])
      convert aux n F hF hB (Q-P) (sub_nonneg.mpr hPQ) h using 1
      unfold err
      ring
    intro k
    induction k with
    | zero =>
      intro G hG _ d hd h
      simpa using ih G hG (b+d) (hPb.trans (le_add_of_nonneg_right hd)) h
    | succ k ih' =>
      intro G hG hgb d hd hgd
      obtain ⟨c, hL, hR⟩ := choose_shave hτ s j hj G
      have one i (hi : avg τ s (shave τ G j c i) ≤
          (avg τ s G + avg τ (insert j s) G) / 2) :
          OK (shave τ G j c i) (b + d/2 / 2^k + k*cost + err) := by
        have hm : shave τ G j c i ≤ G := fun _ => min_le_left ..
        exact ih' _ (fun z => (hm z).trans (hG z))
          ((avg_mono hτ hm _).trans hgb) _ (by positivity)
          (hi.trans (by linarith only [hgb,hgd]))
      convert split G j c _ (one L hL) (one R hR) using 1
      rw [pow_succ', Nat.cast_succ]
      ring

end Induction

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k)

/-- Existence of route pairs, uniformly in the slope. -/
@[expose] public def CanSplit (site : Knot → S) (τ cap err : ℝ) : Prop :=
  ∀ (s : ℝ) {X : Type} [Fintype X] [Nonempty X], vol X ≤ cap →
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → K),
      V + V' = tmul (wire X K) (wire Y K) ∧
      Routes p V site τ s err L ∧ Routes p V' site τ s err R

private lemma pull_split {S' : Type} (f : S' → S) (site : Knot → S') {τ cap err : ℝ}
    (h : CanSplit p (f ∘ site) τ cap err) :
    CanSplit (p.pull f) site τ cap err := by
  intro s X _ _ hx
  obtain ⟨Y,_,_,V,V',he,hv,hv'⟩ := h s hx
  have aux (q) (W : Quad X Y → K) (hW : Routes p W (f ∘ site) τ s err q) :
      Routes (p.pull f) W site τ s err q := by
    intro i j hj
    rw [QPrice.pull_val, QPrice.pull_dist]
    simp only [Layout.wire, Layout.map_prod, Layout.map_atom]
    exact hW i j hj
  exact ⟨Y, inferInstance, inferInstance, V, V', he, aux _ _ hv, aux _ _ hv'⟩

variable [Fintype J] {τ D A err : ℝ} {n : ℕ}
    {X : Type} [Finite X]

/-- Uniform toll bound for the finite restriction given an origin-distance bound D. -/
@[expose] public def tollCap (J : Type) (D : ℝ) : ℝ :=
  (D + Nat.card (Option (J × Knot)) * D) * log 2

/-- Quantitative grid interpolation from splices for the n²-amplified legs. -/
public lemma grid (site : J → Knot → S) (hτ : τ ∈ Set.Ioo 0 1)
    (a : S) (haa : p.dist a a ≤ D) (ha : ∀ j i, p.dist a (site j i) ≤ D)
    (hdist : ∀ j i k, p.dist (site j i) (site j k) ≤ D)
    (hA : 0 ≤ A) (hn : 0 < n)
    (N : Layout J X) (hvol : ∀ j, vol (N.Leg j) ≤ A)
    (hsplit : ∀ j, CanSplit p (site j) τ ((n:ℝ)^2 * vol (N.Leg j)) err)
    (T : X → K) (hT : T ≠ 0) :
    p.real (N.map (fun j => site j M)) T ≤
      (1-τ) * p.real (N.map (fun j => site j L)) T +
      τ * p.real (N.map (fun j => site j R)) T +
      Fintype.card J * ((Fintype.card J * (D * A)) / 2^n +
        (err + tollCap J D) / n) := by
  have : Nonempty X := by
    by_contra! he
    exact hT (by ext x; exact isEmptyElim x)
  have hD := (p.dist_nonneg a a).trans haa

  -- Price profile and range.
  let f (z : Grid J) := p.real (N.map (place site z)) T
  let P := (1-τ) * f (fun _ => L) + τ * f (fun _ => R)
  let r : ℝ := Fintype.card J * (D * A)
  have hr : 0 ≤ r := by unfold r; positivity
  have osc (z z') : f z - f z' ≤ r := by
    refine (le_of_abs_le (p.move_on N T _ _ Finset.univ (by simp))).trans ?_
    rw [show r = ∑ _ : J, D * A by simp [r]]
    exact Finset.sum_le_sum (fun j _ =>
      mul_le_mul (hdist j _ _) (hvol j) (vol_nonneg _) hD)
  have upper (z) : f z ≤ P + r := by
    unfold P
    linarith only [
      mul_le_mul_of_nonneg_left (osc z (fun _ => L)) (sub_nonneg.mpr hτ.2.le),
      mul_le_mul_of_nonneg_left (osc z (fun _ => R)) hτ.1.le]

  -- Restrict to a finite set of sites and control toll.
  let S' := Option (J × Knot)
  let g : S' → S := fun x => Option.elim x a (fun z => site z.1 z.2)
  let q := p.pull g
  let site' (j : J) (i : Knot) : S' := some (j,i)
  have htoll : toll q ≤ tollCap J D := by
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
    have hd (x) : q.dist none x ≤ D := by
      unfold q; rw [QPrice.pull_dist]
      cases x
      · exact haa
      · exact ha _ _
    rw [show (Nat.card S' : ℝ) * D = ∑ _ : S', D by
      simp [Nat.card_eq_fintype_card]]
    exact (q.width_le_star none _).trans
      (add_le_add (hd none) (Finset.sum_le_sum (fun _ _ => hd _)))
  have eq (z) : q.val (N.map (place site' z)) T = ↑(f z) := by
    unfold q
    rw [QPrice.pull_val, ← Layout.map_comp, p.val_eq_real _ hT]
    rfl

  -- Amplify and invoke quantitative induction.
  let cost := err + tollCap J D
  change f (fun _ => M) ≤ P + Fintype.card J * (r/2^n + cost/n)
  rw [← WithBot.coe_le_coe, ← eq]
  apply lift_amplify (f := f) (cap := fun j => vol (N.Leg j)) q site' (pow_pos hn 2) _ N T
    (fun _ => le_rfl) (fun z => (eq z).le)
  rw [Nat.cast_pow]
  let OK := Controls q site' (fun j => (n:ℝ)^2 * vol (N.Leg j))
  have base : ∀ F b, F (fun _ => M) ≤ b → OK F b := by
    intro F b h _ _ _ _ _ _ _ hF
    exact (hF _).trans (WithBot.coe_le_coe.mpr (by gcongr))
  have split : ∀ F j c b, OK (shave τ F j c L) b → OK (shave τ F j c R) b →
      OK F (b + cost) := by
    intro F j c b hL hR
    have hs := pull_split p g (site' j) (hsplit j)
    apply Controls.mono (Controls.split hL hR (hs c))
    unfold cost
    rw [← add_assoc]
    gcongr
  let m := (n:ℝ)^2
  have hm : 0 ≤ m := sq_nonneg _
  have diag : avg τ Finset.univ (fun z => m * f z) = m * P := by
    have un k : pt Finset.univ k = (fun _ : J => k) := by funext; simp [pt]
    rw [avg, un, un]; unfold P; ring
  have he : m * (P + Fintype.card J * (r / 2^n + cost/n)) =
      m*P + (Finset.univ : Finset J).card * ((m*(P+r) - m*P)/2^n + n*cost) := by
    have hc : m * (cost / n) = n * cost := by
      rw [show m = (n : ℝ)^2 from rfl, sq, mul_assoc,
        mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    rw [Finset.card_univ, ← hc]
    ring
  rw [he]
  intro Y I H Z
  exact induction OK hτ (mul_le_mul_of_nonneg_left
    (show P ≤ P+r from le_add_of_nonneg_right hr) hm) base split n Finset.univ
    (fun z => m * f z) (fun z => mul_le_mul_of_nonneg_left (upper z) hm)
    _ le_rfl diag.le Z

end OAI.NumberTheory.BSD.RADCOM.TPM.Motion

namespace OAI.NumberTheory.RankCircuits.Geo

open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor Knot
open OAI.NumberTheory.BSD.RADCOM.TPM.Motion

/-- Interpolate at nearby three-point segments. First choose an amplification
making the grid error small, then choose the metric tolerance for all slopes. -/
public lemma landscape {J : Type} [Fintype J] {t b : ℝ} {length : J → ℝ}
    {f : Grid J → ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hf : (1-t) * f (fun _ => L) + t * f (fun _ => R) < b) {C : ℝ} (hc : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧
    ∀ {S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
      (p : QPrice S v na k) (site : J → Knot → S) (a : S),
    p.dist a a ≤ C → (∀ j i, p.dist a (site j i) ≤ C) →
    (∀ j, Near p.dist (site j) t (length j) η) →
    ∀ [Finite X] (N : Layout J X) (T : X → K),
      (∀ j, vol (N.Leg j) ≤ C) →
      (∀ z, p.val (N.map (place site z)) T ≤ ↑(f z)) →
      p.val (N.map (place site (fun _ => M))) T ≤ ↑b := by
  let r : ℝ := Fintype.card J * ((C+C)*C)
  let err (n : ℕ) : ℝ := Fintype.card J * (r / 2^n + (1 + tollCap J (C+C)) / n)
  have lim : Tendsto err atTop (𝓝 0) := by
    have u := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).const_div_atTop r
    have v := tendsto_natCast_atTop_atTop.const_div_atTop (1 + tollCap J (C+C))
    simpa [err] using (u.add v).const_mul (Fintype.card J : ℝ)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually_lt_const (sub_pos.mpr hf))).exists
  let A := (n:ℝ)^2 * C
  refine ⟨(6 * exp A)⁻¹, by positivity, ?_⟩
  intro S K X _ v na k p site a ha hs hnear _ N T hcap hp
  by_cases hT : T = 0
  · simp [hT]
  have split (j) : CanSplit p (site j) t ((n:ℝ)^2 * vol (N.Leg j)) 1 := by
    intro s Y _ _ hy
    have le : vol Y ≤ A := hy.trans (mul_le_mul_of_nonneg_left (hcap j) (sq_nonneg _))
    obtain ⟨Z,_,_,U,V,h,_,_,_,hr⟩ := splice p ⟨ht.1.le,ht.2.le⟩ (hnear j) s le
    exact ⟨Z, inferInstance, inferInstance, U, V, h, by
      simpa only [mul_inv_cancel₀ (by positivity : (6:ℝ)*exp A ≠ 0)] using hr⟩
  have bound (j i l) : p.dist (site j i) (site j l) ≤ C+C :=
    (p.dist_triangle _ a _).trans (add_le_add ((p.dist_comm ..).le.trans (hs j i)) (hs j l))
  have hh (z) : p.real (N.map (place site z)) T ≤ f z := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT]
    exact hp z
  rw [p.val_eq_real _ hT, WithBot.coe_le_coe]
  refine (grid p site ht a (ha.trans (le_add_of_nonneg_right hc))
    (fun j i => (hs j i).trans (le_add_of_nonneg_right hc)) bound hc hn N hcap split T hT).trans ?_
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hh (fun _ => L)) (sub_nonneg.mpr ht.2.le))
    (mul_le_mul_of_nonneg_left (hh (fun _ => R)) ht.1.le)) (le_refl (err n))).trans ?_
  exact (lt_sub_iff_add_lt'.mp he).le

end OAI.NumberTheory.RankCircuits.Geo

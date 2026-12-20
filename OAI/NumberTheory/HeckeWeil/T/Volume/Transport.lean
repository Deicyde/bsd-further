/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Band

/-!
# Transport via an atom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {K R X : Type} [Field K] [Finite R] [Finite X]

open Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

namespace Price

variable (P : Price Site C) (r)

omit [Finite X] in
lemma squeezed_view {S : Type} {V : View S X} (hx : V.Separates) :
    V.map (fun _ => (0 : Site)) = View.atom 0 _ := by
  ext a x y
  constructor
  · rintro h rfl; exact hx (fun i => h i rfl)
  · rintro h i e
    rw [show x = y from h e.symm]

lemma dist0 (J : ℝ) : dist (hub J) (cloud r 0) = |J| := by
  rw [show cloud r 0 = 0 by simp [cloud], dist_zero_right, norm_hub]

end Price

/-- Hub rent. -/
def rent (C : Tariff K) (R : Type) (J : ℝ) := (J + C.c) * Real.log (Nat.card R)

namespace Price
variable (P : Price Site C) (r)

/-- Hub price net of rent. -/
def net (g : Gen K R) (J : ℝ) := P.hubReal r g J - rent C R J

lemma net_empty [IsEmpty R] (g : Gen K R) (J : ℝ) : P.net r g J = 0 := by
  simp [net, hub_empty, rent]

lemma net_anti (hg : g.Full) : Antitone (P.net r g) := by
  intro I J hij
  cases isEmpty_or_nonempty R
  · rw [net_empty, net_empty]
  have h := P.band_dist r g 0 (hub I) (hub J)
  rw [dist_hub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hij), ← hub_band, ← hub_band,
    ← P.hub_coe r hg.tensor_ne_zero, ← P.hub_coe r hg.tensor_ne_zero,
    ← WithBot.coe_add, WithBot.coe_le_coe] at h
  unfold net rent
  linarith

lemma net_lim (hg : g.Full) : Tendsto (P.net r g) atTop (𝓝 (P.vol r g)) := by
  cases isEmpty_or_nonempty R
  · simp [vol, funext (P.net_empty r g)]
  -- A right inverse recovers the identity wire after moving all columns to zero.
  let := Fintype.ofFinite g.X
  obtain ⟨B, hB⟩ := full_iff_exists_mul.mp hg
  have eh (i y : R) : (1 : Matrix R R K) i y = mv B.transpose (g.T i) y := by
    rw [mv_apply]; simp only [Matrix.transpose_apply, mul_comm _ (g.T i _)]
    change _ = (g.T * B) _ _
    rw [hB]
  let V := g.view.map (cloud r)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, C.toll g.s 0 B.transpose ≤ ↑m := by
    cases C.toll g.s 0 B.transpose
    · exact ⟨0, bot_le⟩
    · exact ⟨_, le_rfl⟩
  have bb : BddBelow (Set.range (P.net r g)) := by
    refine ⟨-(freight V id (fun _ => 0) + m), ?_⟩
    rintro _ ⟨J, rfl⟩
    have h := ((P.flux_map V id (fun _ => 0)).prod_left _).score
      ((Ctx.slotScore (hub J) (0 : R → ℝ)).prod ((g.hs.map (cloud r)).map _)) g.tensor
    rw [View.map_id, squeezed_view (show V.Separates from sep_map g.sep _)] at h
    have comp : P.band r (wire K R 0) (hub J) 0 ≤ P.band r g (hub J) 0 +
        ↑(freight V id (fun _ => 0) + m) := by
      have z : (wire K R 0).view.map (cloud r) = View.atom 0 R := by
        change (View.atom 0 R).map (cloud r) = _
        rw [View.map_atom, show cloud r 0 = 0 by simp [cloud]]
      unfold band place
      rw [z, WithBot.coe_add, ← add_assoc]
      exact (P.sc_slot (View.separates_atom ..) (Ctx.slotScore (hub J) (0 : R → ℝ))
        (Ctx.slotScore 0 g.s) (Ctx.slotScore 0 (0 : R → ℝ)) (IsLocal.atom _ B.transpose)
        (T := g.tensor) (U := (wire K R 0).tensor) eh).trans (add_le_add h hm)
    rw [← P.hub_band, ← P.hub_band, ← P.hub_coe r (full_wire K R 0).tensor_ne_zero,
      ← P.hub_coe r hg.tensor_ne_zero, ← WithBot.coe_add, WithBot.coe_le_coe,
      hub_wire, dist0] at comp
    have ha := mul_le_mul_of_nonneg_right (le_abs_self J) (log_natCard_nonneg R)
    unfold net rent
    linarith only [ha, comp]
  have h := tendsto_atTop_ciInf (P.net_anti r hg) bb
  rw [vol, ite_eq_left ‹Nonempty R›]
  change Tendsto _ _ (𝓝 (limUnder atTop (P.net r g)))
  rwa [h.limUnder_eq]

lemma net_ge (hg : g.Full) (J : ℝ) : P.vol r g ≤ P.net r g J :=
  (P.net_anti r hg).le_of_tendsto (P.net_lim r hg) J

end Price

end OAI.NumberTheory.HeckeWeil.T

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Law

/-!
# Volume geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter

variable {K R X : Type} [Field K] [Finite R] [Finite X]

open Gen

variable {C : Tariff K} {r : ℝ} {g h : Gen K R}

namespace Law

variable (L : Law Site C) (r)

lemma v_cvx {j : Gen K R} (hg : g.Full) (hh : h.Full) (hj : j.Full)
    {a b : ℝ} (hab : a + b = 1)
    (hyp : ∀ (P : Price Site C) J, P.hubReal r j J ≤ a * P.hubReal r g J + b * P.hubReal r h J) :
    L.vol r j ≤ a * L.vol r g + b * L.vol r h := by
  refine le_of_tendsto_of_tendsto' (L.net_lim r hj)
    (((L.net_lim r hg).const_mul a).add ((L.net_lim r hh).const_mul b)) fun J => ?_
  obtain rfl : a = 1 - b := by linarith
  unfold net hubReal; linarith [hyp L.price J]

lemma v_convex (hg : g.Full)
    {s t u} (hs : g.view.Score s) (ht : g.view.Score t) (hu : g.view.Score u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : u = a • s + b • t) :
    L.vol r (g.rescore u hu) ≤ a * L.vol r (g.rescore s hs) + b * L.vol r (g.rescore t ht) := by
  subst u
  apply L.v_cvx r _ _ _ hab
  · intro P J
    exact P.real_convex (Ctx.sep_place g r (hub J))
      (Ctx.sc_place (g.rescore _ hs) ..) (Ctx.sc_place (g.rescore _ ht) ..) g.tensor ha hb hab
  all_goals exact hg

lemma v_joint (hc : ¬ C.arch)
    {S : Type} {V : View S X} (hV : V.Separates)
    {s t u} (hs : V.Score s) (ht : V.Score t) (hu : V.Score u)
    {T : Matrix R X K} (hT : LinearIndependent K T)
    (f g : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : u = a • s + b • t) :
    L.vol r (Gen.placed hV T (a • f + b • g) u (hu.map _)) ≤
      a * L.vol r (Gen.placed hV T f s (hs.map _)) +
      b * L.vol r (Gen.placed hV T g t (ht.map _)) := by
  subst u
  apply L.v_cvx r _ _ _ hab
  · intro P J
    let W := (View.atom (none : Option S) R).prod (V.map some)
    let k (q : S → Plane) (x : Option S) := x.elim (hub J) (cloud r ∘ q)
    have hk : a • k f + b • k g = k (a • f + b • g) := by
      funext x
      cases x
      · simp [k, ← add_smul, hab]
      · apply WithLp.ofLp_injective
        simp [k, cloud, smul_add, smul_comm r]
    have sc {z} (hz : V.Score z) : W.Score (z ∘ Prod.snd) :=
      (hz.map _).comap _ (fun _ _ _ e => e.2)
    have hw : W.Separates := (View.separates_atom ..).prod (sep_map hV _)
    have q := P.real_joint hc hw (sc hs) (sc ht) (k f) (k g)
      (fun i => T i.1 i.2) ha hb hab
    rw [hk] at q
    simp only [Price.hubReal, Price.hubPrice, place, placed, View.map_map]
    simp only [W, View.map_prod, View.map_atom, View.map_map] at q
    exact q
  all_goals exact hT

lemma v_offset_le [Nonempty R] (hg : g.Full) (e : Plane) (J : ℝ) :
    L.net r g (2 * J) ≤
      (L.score (g.place r (hub J + cloud r e)) (g.s ∘ Prod.snd) g.tensor - rent C R J) +
        (dist (hub J) (cloud r e) - J) * Real.log (Nat.card R) := by
  let a := hub J + cloud r e
  have q : L.price.hubReal r g (2 * J) ≤
      L.price.scoreReal (g.place r a) (g.s ∘ Prod.snd) g.tensor +
        dist a (hub (2 * J)) * Real.log (Nat.card R) := by
    rw [← WithBot.coe_le_coe, L.price.hub_coe r hg.tensor_ne_zero, WithBot.coe_add,
      L.price.coe_sc (Ctx.sep_place ..) _ hg.tensor_ne_zero]
    exact ((L.price.flux_atom _ _).prod_right _).score (Ctx.sc_place ..) _
  have d : dist a (hub (2 * J)) = dist (hub J) (cloud r e) := by
    rw [show hub (2 * J) = hub J + hub J by apply WithLp.ofLp_injective; simp [hub, two_mul],
      dist_comm]
    exact dist_add_left ..
  rw [d] at q
  unfold net hubReal score rent
  dsimp [a] at q
  linarith

lemma v_transl_le (hl : L.Good) (hg : g.Full) (e : Plane) :
    L.vol r (g.move (· + e)) ≤ L.vol r g := by
  cases isEmpty_or_nonempty R
  · rw [v_empty, v_empty]
  let h := g.move (· + e)
  have hh : h.Full := hg
  have q := (L.net_lim r hg).add ((dist_cloud_lim r e).mul_const (Real.log (Nat.card R)))
  rw [zero_mul, add_zero] at q
  refine ge_of_tendsto' q fun J => (L.net_ge r hh (2 * J)).trans ((L.v_offset_le r hh e J).trans ?_)
  have eq : h.place r (hub J + cloud r e) = (g.place r (hub J)).map (· + cloud r e) := by
    simp only [place, h, move, View.map_prod, View.map_atom, View.map_map]
    congr 2
    funext x; apply WithLp.ofLp_injective; simp [cloud, smul_add]
  change (L.score _ (g.s ∘ Prod.snd) g.tensor - _) + _ ≤ _
  rw [eq, hl.transl (Ctx.sep_place ..) (Ctx.sc_place ..)]
  exact le_rfl

lemma v_transl (hl : L.Good) (hg : g.Full) (e : Plane) :
    L.vol r (g.move (· + e)) = L.vol r g := by
  refine le_antisymm (L.v_transl_le r hl hg e) ?_
  have h := L.v_transl_le r hl (hg.move (· + e)) (-e)
  rw [show (g.move (· + e)).move (· + -e) = g by
    simp only [move, View.map_map, show (· + -e) ∘ (· + e) = id by ext; simp, View.map_id]] at h
  exact h

end Law

end OAI.NumberTheory.HeckeWeil.T

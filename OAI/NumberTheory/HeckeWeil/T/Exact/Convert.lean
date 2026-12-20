/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Cube.Base
public import OAI.NumberTheory.HeckeWeil.T.Norm.Op
public import OAI.NumberTheory.HeckeWeil.T.Width.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
public import OAI.NumberTheory.RankCircuits.QPrice.Direct
import OAI.NumberTheory.Transcendence.TensorRate.FlatLaw
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

/-!
# TensorPrice flat homogeneous price as exact price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (logBot scaleBot)
open scoped Classical

namespace Convert

open Schanuel OAI.NumberTheory.Transcendence.TensorRate TensorPrice

variable {E K : Type} [Field K]
variable (p : TensorPrice.Price K E)
variable {X Y : Type} [Finite X] [Finite Y]

/-- Log quote in nats. -/
def v (L : Layout E X) (T : X → K) : WithBot ℝ :=
  logBot (p.ρ (Raw.of L T).obj)

lemma bot {L : Layout E X} {T : X → K} : v p L T = ⊥ ↔ T = 0 := by
  rw [v, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_eq_bot]
  change _ ↔ (Raw.of L T).val = 0
  rw [← Raw.obj_zero]
  exact ⟨fun h ↦ Classical.byContradiction fun g ↦ (p.pos_ρ g).ne' h, fun e => by rw [e, p.ρ_zero]⟩

lemma v_eq {T : X → K} (hT : T ≠ 0) (L : Layout E X) :
    v p L T = ↑(p (Raw.of L T).obj * Real.log 2) := by
  have ne : (Raw.of L T).obj ≠ 0 := mt Raw.obj_zero.mp hT
  rw [v, p.ρ_of ne, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot, ite_eq_right (by positivity), Real.log_rpow (by norm_num)]

lemma prod (L : Layout E X) (M : Layout E Y) (T U) :
    v p (L.prod M) (tmul T U) = v p L T + v p M U := by
  unfold v
  change logBot (p.ρ ((Raw.of L T).obj * (Raw.of M U).obj)) = _
  rw [p.ρ_mul, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_mul]

lemma res {L : Layout E X} {M : Layout E Y} {T U} (h : L.Res T M U) :
    v p M U ≤ v p L T :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_mono (p.nonneg_ρ _) (p.ρ_res (Obj.res_obj.mpr h))

lemma smul (L : Layout E X) (a : K) (T) :
    v p L (a • T) = (Tariff.cold K).scalar a + v p L T := by
  by_cases ha : a = 0
  · subst a; simp [bot]
  rw [Tariff.cold_scalar ha, zero_add]
  have g (b : K) (t) : v p L (b • t) ≤ v p L t := by
    rw [show b • t = (fun x => t x * b) from funext fun _ => mul_comm ..]
    exact res _ (Layout.res_mul t (L.pure_const b))
  exact le_antisymm (g ..) (by simpa [ha] using g a⁻¹ (a • T))

lemma linear {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    v p M (mv A T) ≤ v p L T + (Tariff.cold K).charge ((Tariff.cold K).op A) := by
  by_cases ha : A = 0
  · simp [ha, (bot p).mpr rfl]
  rw [← Tariff.feeOp, Tariff.cold_feeOp ha, add_zero]
  apply res
  let := Fintype.ofFinite X
  unfold mv
  simpa only [finsum_eq_sum_of_fintype, mul_comm] using Layout.res_pull_contract T
    (show (M.prod L).Local L Prod.snd from fun _ _ _ h => h.2) h

variable [NormedAddCommGroup E]

-- Via wire, as in OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement.
lemma move (hd : p.d = dist) (L : Layout E Y) (a b : E) (T) :
    v p ((Layout.atom b X).prod L) T ≤
      v p ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X)) := by
  by_cases hX : Nonempty X
  swap
  · have := not_nonempty_iff.mp hX
    rw [(bot p).mpr (Subsingleton.elim T _)]
    exact bot_le
  have nz : wire X K ≠ 0 := by
    let x := Classical.choice hX
    exact fun h => by simpa [wire] using congrFun h (x, x)
  have w : v p (Layout.wire a b X) (wire X K) = ↑(dist a b * Real.log (Nat.card X)) := by
    rw [v_eq p nz]
    change (↑(p (Raw.edge K a b X).obj * Real.log 2) : WithBot ℝ) = _
    rw [p.edge, hd, mul_assoc, bits, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  rw [← w, ← prod]
  apply res
  let := Fintype.ofFinite X
  let M := ((Layout.atom b X).prod L).prod (Layout.atom a X)
  have hf : M.Local (((Layout.atom a X).prod L).prod (Layout.wire a b X))
      (fun q => ((q.2, q.1.2), (q.2, q.1.1))) :=
    fun _ _ _ h => ⟨⟨h.2, h.1.2⟩, h.2, h.1.1⟩
  simpa [wire] using Layout.res_pull_contract (tmul T (wire X K)) hf (M.pure_const (1 : K))

open OAI.NumberTheory.RankCircuits in
def quote : QPrice E (Tariff.cold K).abv true 1 where
  val := v p
  val_eq_bot := bot p
  val_tmul := prod p
  val_smul := smul p
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    rw [funext h]
    exact res p (Layout.res_kernel T hf)
  binary s hs := by
    let g : s → E := Subtype.val
    refine ⟨p.width g * Real.log 2, ?_⟩
    intro X _ L hL t u
    by_cases h : t + u = 0
    · rw [(bot p).mpr h]
      exact bot_le
    let x : Fin 2 → X → K := ![t,u]
    have e : ∑ i, x i = t + u := Fin.sum_univ_two x
    obtain ⟨i,hi,b⟩ := p.sum_hit L x g (fun a ha => ⟨⟨a,hL ha⟩,rfl⟩)
      (Raw.obj_ne.mpr (by rwa [e]))
    rw [e,bits_two,mul_one] at b
    have m : v p L (x i) ≤ max (v p L t) (v p L u) := by
      fin_cases i
      · exact le_max_left ..
      · exact le_max_right ..
    refine le_trans ?_ (add_le_add m (le_refl _))
    rw [v_eq p h, v_eq p (Raw.obj_ne.mp hi), ← WithBot.coe_add, WithBot.coe_le_coe, ← add_mul]
    exact mul_le_mul_of_nonneg_right b (Real.log_nonneg (by norm_num))

omit [NormedAddCommGroup E] in
lemma quote_width {s : Finset E} (hs : s.Nonempty) :
    (quote p).width s = p.width (Subtype.val : s → E) := by
  let g : s → E := Subtype.val
  have h : shared s Bool K ≠ 0 := Raw.obj_ne.mp (Raw.label_ne K g Bool)
  change (v p (Layout.shared g Bool) (shared s Bool K)).unbotD 0 / Real.log 2 = _
  rw [v_eq p h, WithBot.unbotD_coe, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  change p (Raw.label K g Bool).obj = _
  rw [p.label, bits_bool, mul_one]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NumberField K] [Laws]

lemma flat (hd : p.d = dist) {s : Finset E} (hs : s.Nonempty) :
    p.width (Subtype.val : s → E) = width s := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  let := Cube.Geodesic.geometry (Classical.arbitrary (K →+* ℂ))
  have jc : WidthConvex (LabelPrice.ofPrice p) := by
    intro I _ _ f g h t ht he
    have j := Cube.Geodesic.joint p f g h ht he (Raw.label K id (Fin 2)).obj
    simpa only [Price.pull_apply, ← Raw.map_obj, Raw.map_label, Function.comp_id] using! j
  rw [width_W]
  exact WidthConvex.flat (LabelPrice.ofPrice p) jc convex_univ id (fun x _ y _ => congrFun (congrFun hd x) y) hs (Set.subset_univ _)

/-- Convert a flat price to `Price`. -/
def price (hd : p.d = dist) : Price E (Tariff.cold K) where
  val := v p
  val_eq_bot := bot p
  val_tmul := prod p
  val_smul := smul p
  val_mv := linear p
  move := move p hd
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show (Tariff.cold K).c = 0 by simp, add_zero, ← flat p hd hs, ← quote_width p hs]
    exact (quote p).direct hs hL hT

omit [FiniteDimensional ℝ E] in
lemma subadd (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p)
    {I : Type} (f g : I → E) (x) :
    p (Obj.map (f + g) x) ≤ p (Obj.map f x) + p (Obj.map g x) := by
  let t : ℝ := 1 / 2
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num [t]
  let h := (t • ·) ∘ (f + g)
  have k (i : I) : h i = AffineMap.lineMap (f i) (g i) t := by
    rw [AffineMap.lineMap_apply_module, show 1 - t = t by norm_num [t], ← smul_add]
    rfl
  let := Cube.Geodesic.geometry (Classical.arbitrary (K →+* ℂ))
  have j := Cube.Geodesic.joint p f g h ht (fun i => by
    rw [hd, k]
    exact ⟨by rw [dist_left_lineMap, Real.norm_of_nonneg ht.1],
      by rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]⟩) x
  simp only [Price.pull_apply] at j
  unfold h at j
  rw [← Obj.map_map, show p (Obj.map (t • ·) _) = _ from hp _ ht.1 _] at j
  unfold t at j
  linarith only [j]

/-- Convert a homogeneous flat price to `ExactPrice`. -/
def exactPrice (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p) :
    ExactPrice E K where
  toPrice := price p hd
  hom L T r hr := by
    change v p _ _ = scaleBot r (v p L T)
    by_cases h : T = 0
    · simp [h, (bot p).mpr rfl]
    rw [v_eq _ h, v_eq _ h, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
      show p (Raw.of (L.map (r • ·)) T).obj = r * p (Raw.of L T).obj
        from hp r hr.le (Raw.of L T).obj, mul_assoc]
  transl L T e := by
    change v p _ _ = v p L T
    by_cases h : T = 0
    · simp [h, (bot p).mpr rfl]
    let x := (Raw.of L T).obj
    have le (f : E → E) (c : E) : p (Obj.map (fun a => f a + c) x) ≤ p (Obj.map f x) := by
      simpa only [p.colocate, add_zero] using! subadd p hd hp f (fun _ => c) x
    rw [v_eq _ h, v_eq _ h]
    congr 2
    change p (Obj.map (· + e) x) = p x
    apply le_antisymm
    · simpa only [Obj.map_id] using! le id e
    · have b := le (· + e) (-e)
      rwa [show (fun a => a + e + -e) = id by funext; simp, Obj.map_id] at b

lemma real (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p) (L : Layout E X) (T : X → K) :
    (exactPrice p hd hp).real L T = p (Raw.of L T).obj * Real.log 2 := by
  change (v p L T).unbotD 0 = _
  by_cases h : T = 0
  · rw [(bot p).mpr h, WithBot.unbotD_bot, Raw.obj_zero.mpr h, p.zero, zero_mul]
  rw [v_eq _ h, WithBot.unbotD_coe]

end Convert

end OAI.NumberTheory.HeckeWeil.T

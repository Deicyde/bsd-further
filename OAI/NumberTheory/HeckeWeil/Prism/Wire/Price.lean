/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Packets
public import OAI.NumberTheory.HeckeWeil.Prism.Bose
import OAI.NumberTheory.HeckeWeil.T.Score.Joint
import OAI.NumberTheory.RankCircuits.Bose.Formula

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open SaleProof
open T OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open OAI.NumberTheory.RankCircuits ScoreSector
open OAI.NumberTheory.ExtendedRiemannHypothesis (trivAV trivAV_ultra)
open scoped Classical RealInnerProductSpace

variable {R : Type} [Fintype R] (P : Price Site (Tariff.cold ℚ))

private def coldPrice := P.toERH (by simp [Tariff.cold]) (trivAV_ultra ℚ)
  (fun _ => by simp [Tariff.scalar, Tariff.charge, Tariff.cold])

section Layout

variable (F : Feat ℚ) (L : Layout Site F.X)
  (hl : ∀ a x y, F.v.rel a x y ↔ L.rel a x y)

private def restricted (B : Set F.X) (hB : Box F.v B) : Layout Site B where
  rel := (F.cut B).v.rel
  equivalence := (F.cut B).v.equivalence
  separate h := (F.cut B).sep h
  glue x f := by
    obtain ⟨y, hy⟩ := L.glue x.val (fun s => (f s).val)
    have hs (s) := (hl s _ _).mpr (hy s)
    exact ⟨⟨y, hB y fun s => ⟨_, (f s).prop, hs s⟩⟩, hs⟩

include hl

-- Each finite cut and its power boxes give sector bounds.
private lemma sale_le {r : ℝ} (hw : L.IsScore F.s)
    (h : (coldPrice P).sector L F.s F.val ≤ r) : sale P F ≤ r := by
  let Q := coldPrice P
  refine iSup_le fun B => ?_
  let M := restricted F L hl B.val B.prop
  have hm : M.Local L Subtype.val := fun s _ _ e => (hl s _ _).mp e
  change embedBot (P.score M.view (F.fin B).s (F.fin B).val) ≤ embedBot r
  rw [embedBot_le]
  refine P.sc_le fun n hn D hd b hb => ?_
  let N := Layout.pi fun _ : Fin n => M
  let A := Layout.pi fun _ : Fin n => L
  let f : (Fin n → B.val) → Fin n → F.X := fun x i => (x i).val
  have hf : N.Local A f := fun s _ _ e i => hm s (e i)
  change P.book.vval N.view _ + ↑b ≤ _
  rw [P.rules.vval_view, ← embedBot_le, map_nsmul, embedBot_coe]
  change embedBot (Q.val N _ + ↑b) ≤ _
  rw [← Q.sector_const_eq]
  refine le_trans (Q.sector_le_of_pull_mul (Layout.IsScore.pi (fun _ : Fin n => hw))
    hf (box_pure (L := N) hd) (T := tpi (fun _ => F.val)) ?_ ?_) ?_
  · intro x
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
      rfl
    · simp [hx]
  · intro x hx
    have hxD : x ∈ D := by by_contra e; simp [e] at hx
    rw [Set.indicator_of_mem hxD, map_one, Real.log_one, add_zero]
    exact (hb x hx).ge
  · rw [Q.sector_tpi (fun _ => hw), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact nsmul_le_nsmul_right h n

-- The words read by a flat trial form a finite box in the product layout.
private lemma sector_le_sale [Price.ScoreRules] :
    (coldPrice P).sector L F.s F.val ≤ sale P F := by
  let Q := coldPrice P
  refine Q.sector_le fun t ht a ha => ?_
  let G := Feature.prod (fun _ : t.I => F)
  let B := Set.range t.word
  have hB : Box G.v B := by
    intro x hx
    have h (s) : ∃ b, ∀ i, F.v.rel s (x i) (t.word b i) := by
      obtain ⟨_, ⟨b, rfl⟩, e⟩ := hx s
      exact ⟨b, e⟩
    choose b hb using h
    obtain ⟨y, hy⟩ := t.M.glue a b
    exact ⟨y, G.sep fun s i =>
      F.v.trans ((hl s _ _).mpr (t.loc i s (hy s))) (F.v.symm (hb s i))⟩
  let A := Layout.pi (fun _ : t.I => L)
  have hA : ∀ s x y, G.v.rel s x y ↔ A.rel s x y :=
    fun _ _ _ => forall_congr' fun i => hl _ _ _
  let M := restricted G A hA B hB
  let u : t.A → B := fun x => ⟨_, Set.mem_range_self x⟩
  have hu : t.M.Local M u := fun s _ _ e i => (hl s _ _).mpr (t.loc i s e)
  have hu' : Q.val t.M (t.read F.val) ≤ Q.val M (G.cut B).val :=
    Q.val_le_of_pull hu (fun _ => rfl)
  have hw : (G.cut B).s = fun _ => t.score F.s a := by
    funext x
    obtain ⟨_, b, rfl⟩ := x
    exact ht b a
  have : Finite B := Set.finite_range t.word
  have hv := sale_cut (P := P) (F := G) hB
  rw [sale_finite, Feature.score, hw] at hv
  change costEmb (P.score M.view _ _) ≤ sale P (Feature.prod (fun _ : t.I => F)) at hv
  rw [Price.score_const_layout, sale_prod, Finset.sum_const, Finset.card_univ] at hv
  by_contra! lt
  obtain ⟨r,hr,hp⟩ := EReal.exists_between_coe_real lt
  have hle := (embedBot_le.mpr (add_le_add hu' (le_refl (↑(t.score F.s a) : WithBot ℝ)))).trans
    (hv.trans (nsmul_le_nsmul_right hr.le _))
  rw [Q.val_eq_real _ (fun e => ha (congrFun e a)), ← WithBot.coe_add, embedBot_coe,
    ← EReal.coe_nsmul, EReal.coe_le_coe_iff, nsmul_eq_mul, mul_comm] at hle
  exact (EReal.coe_lt_coe_iff.mp hp).not_ge ((div_le_iff₀ t.cast_len_pos).mpr hle)

end Layout

/-- Envelope of the two taps. -/
def chart (x : Plane) (z : Site) := max ⟪posn x false, z⟫ ⟪posn x true, z⟫

def base (J t : ℝ) (z : Site) := ⟪hub J, z⟫ - t

def excess (f g : Site → ℝ) := ∫ z, (f z - g z)⁺ ∂bose

/-- Tape price formula. -/
def amount (x : Plane) (J t : ℝ) := Nat.card R * excess (chart x) (base J t)

/-- Root intercept high enough. -/
def ready (t : ℝ) := 0 < -t

variable (x : Plane)

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

private def single (J t : ℝ) : Feat ℚ where
  X := (Bool → ℕ) × ℕ
  v := (View.pi fun i => View.atom (posn x i) ℕ).prod (View.atom (hub J) ℕ)
  sep := fun _ _ h => Prod.ext (funext fun i => (h _).1 i rfl) ((h _).2 rfl)
  s n := t * n.2
  hs := .site (hub J) fun _ _ h => congrArg (fun n : ℕ => t * n) (h.2 rfl)
  val n := if ∑ i, n.1 i = n.2 then 1 else 0

-- Separate the tape by wire coordinate, with the total degree visible at the hub.
private lemma sale_tape [Price.ScoreRules] (J t : ℝ) :
    sale P (tape (R := R) x J t) =
      ∑ _ : R, sale P (single x J t) := by
  rw [← sale_prod P (F := fun _ : R => single x J t)]
  let f (n : Notes R) (z : R) := (fun i => n i z, row n z)
  refine sale_match P id f ⟨?_, fun n _ => ⟨n,rfl⟩, ?_, ?_, ?_⟩
  · intro a n m
    change ((a = hub J → row n = row m) ∧ (∀ i, a = posn x i → n i = m i)) ↔
      ∀ z, (∀ i, a = posn x i → n i z = m i z) ∧ (a = hub J → row n z = row m z)
    simp only [funext_iff, forall_and]
    exact (and_comm.trans (and_congr (forall_congr' fun _ => forall_comm) forall_comm)).trans
      (and_congr forall_comm Iff.rfl)
  · intro y hy
    change ∏ z, (if ∑ i, (y z).1 i = (y z).2 then (1:ℚ) else 0) ≠ 0 at hy
    refine ⟨fun i z => (y z).1 i, funext fun z => Prod.ext rfl ?_⟩
    simpa [f,row] using Finset.prod_ne_zero_iff.mp hy z (Finset.mem_univ _)
  · intro n
    change (1:ℚ) = ∏ z, if ∑ i, n i z = row n z then 1 else 0
    simp [row]
  · intro n _
    change load n * t = ∑ z, t * (row n z : ℝ)
    rw [← deg_row, mul_comm]
    simp [deg,Finset.mul_sum]

private lemma model_quote (J : ℝ) {t : ℝ} (ht : ready t) :
    (coldPrice P).sector (Bose.modelLayout (hub J) (posn x))
      (single x J t).s (single x J t).val = ↑(excess (chart x) (base J t)) := by
  let Q := coldPrice P
  let r : Chip.Pair Site := ⟨hub J, -t⟩
  let u : Bool → Chip.Pair Site := fun i => ⟨posn x i, 0⟩
  let F := Finset.univ.image u
  have hg : Bose.Good r F := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Or.inl ht
  have hdist (a b : Site) : Q.d (id a) (id b) = dist a b := by
    let : DecidableEq Site := Classical.typeDecidableEq _
    exact width_pair a b
  have h := (Bose.thermal_formula Q id hdist hg one_pos).2
  have hc := Bose.coe_thermal Q hg id one_pos
  rw [h] at hc
  have hid : Bose.billPair (id : Site → Site) 1 = id := by
    funext p
    ext <;> simp [Bose.billPair]
  rw [hid, id_eq, Finset.image_id,
    Bose.model_index Q _ _ u (fun _ => by simp only [F, Finset.mem_image, Finset.mem_univ, true_and])] at hc
  have he : (fun n : (Bool → ℕ) × ℕ =>
      ∑ i, (u i).score * n.1 i - r.score * n.2) = (single x J t).s := by
    ext n
    simp [r, u, single]
  rw [he] at hc
  refine hc.symm.trans (congrArg Real.toEReal ?_)
  unfold excess
  refine integral_congr_ae (.of_forall fun p => ?_)
  change Bose.gain r F p = (chart x p - (base J t) p)⁺
  apply le_antisymm
  · rw [Bose.gain_le_iff]
    refine ⟨posPart_nonneg _, ?_⟩
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    cases i <;>
      simp [inner_sub_left, r, u, base, chart, posPart_def] <;> grind
  · rw [posPart_def, max_le_iff]
    have ⟨hn,hb⟩ := (Bose.gain_le_iff r F p _).mp (le_refl _)
    obtain ⟨ha,hc⟩ := And.intro (hb _ (Finset.mem_image_of_mem u (Finset.mem_univ false)))
      (hb _ (Finset.mem_image_of_mem u (Finset.mem_univ true)))
    refine ⟨?_,hn⟩
    simp [inner_sub_left, r, u, base, chart] at ha hc ⊢
    grind

lemma tape_price [WidthRules] [Price.ScoreRules] (J : ℝ) {t : ℝ} (ht : ready t) :
    sale P (tape (R := R) x J t) = (amount (R := R) x J t : ℝ) := by
  let F := single x J t
  let L := Bose.modelLayout (hub J) (posn x)
  have hl (a) (y z : F.X) : F.v.rel a y z ↔ L.rel a y z := Iff.rfl
  have hw : L.IsScore F.s :=
    Layout.At.isScore (s := hub J) fun _ _ h => congrArg (fun n : ℕ => t*n) (h.2 rfl)
  have e := model_quote P x J ht
  have he := le_antisymm (sale_le P F L hl hw e.le) (e.ge.trans (sector_le_sale P F L hl))
  rw [sale_tape, Finset.sum_const, Finset.card_univ, he, ← EReal.coe_nsmul,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

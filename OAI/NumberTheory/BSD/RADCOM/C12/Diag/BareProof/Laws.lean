/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Witness
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight

/-!
# Properties of Bare families at every rotation
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.BareProof
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
  {F : W.Strong V} {L : Joint U V D} {Φ : CoreAction W G}
variable {P : Pack F L} {c : ι → ℝ} {B : ZSeq G ι → D.C.Ob}
variable [Φ.Optimal]

variable {Q : Pack F L} {C : ZSeq G ι → D.C.Ob}
  [FreeUl U] [Pack.Family F L] [SlideOps F L Φ] [ChartTheory]
  {z : ZSeq G ι} {f : D.G.Arr} {x : D.G.Cut}

lemma plus (a : Bare Φ c P B) (b : Bare Φ c Q C) :
    Bare Φ c (P+Q) (fun z => B z ⊞ C z) := by
  obtain ⟨_, h⟩ := a.exists_slide
  obtain ⟨_, k⟩ := b.exists_slide
  exact (h.plus k).bare

lemma price (a : Bare Φ c P B) (hx : P.Wit x) (rx : D.Reg (B z) x) (w) :
    D.chart.deg (B w) x = (w.lim U).R / (z.lim U).R * D.chart.deg (B z) x := by
  rw [chart_deg, div_mul_eq_mul_div, mul_div_assoc,
    (cost a hx rx w).2, mul_div_cancel₀ _ (w.lim U).R_pos.ne']

lemma price_d (a : Bare Φ c P B) (z w) :
    D.chart.d (B w) = (w.lim U).R / (z.lim U).R * D.chart.d (B z) := by
  rw [Chart.d, Chart.d, shell_eta, a.eta z, a.eta w]
  exact price a P.wit_full ((a.eta z) ▸ D.chart_law.full (a.bundle z)) w

lemma reflexive (a : Bare Φ c P B) (z) :
    D.chart.Isom (B z) (B z) P.base.id := by
  rw [← a.eta z]
  exact D.chart_law.isom_id (a.bundle z)

public theorem laws : Bare.Laws F L Φ where
  reg a hx rx w := (cost a hx rx w).1
  d a z := by
    have hd (A : D.C.Ob) : D.chart.d A = D.d A := D.deg_full _
    simpa [hd] using price_d a 1 z

lemma sat (a : Bare Φ c P B) (hx : P.Wit x) (rx : D.Reg (B 1) x) :
    Bare Φ c (P.pre x) (fun z => D.pre (B z) x) ∧
      Bare Φ c (P.post x) (fun z => D.post (B z) x) := by
  obtain ⟨s,h⟩ := a.exists_slide
  have : Slide.Shows.Laws F L Φ := witnessLaws
  obtain ⟨_,_,w⟩ := h.witness hx rx
  exact SlideOps.sat h hx w

lemma of_mono (a : Bare Φ c P B) (q : Q.NL) (g : Q.Graph P f)
    (m : f.Mono) (t : ∀ z, D.chart.Tight (C z) (B z) f) : Bare Φ c Q C := by
  have tg := q.tight a.nl g
  have w := tg.im
  have r z := (t z).im D.chart_law
  have b := (sat a w (r 1)).1
  let i := P.base.incl f.im
  have im : i.im = f.im := Ob.im_incl w.le
  have tgt := w.incl.on.tgt.trans g.on.tgt.symm
  have e := Arr.comp_into m tgt im.le
  have iso := Arr.iso_into (Ob.mono_incl ..) m tgt im
  have graph : (P.pre f.im).Graph Q (i.into f) :=
    tg.cancel_mono m
      ⟨(Arr.src_into ..).trans w.incl.on.src, (Arr.tgt_into ..).trans g.on.src⟩
      (by rw [e]; exact w.incl.graph)
  refine b.of_isom q ⟨b.nl.tight q graph, iso⟩ (fun z => ⟨?_, iso⟩)
  apply ((t z).tight_post D.chart_law m ((Arr.tgt_into ..).trans (t z).on.src)).mp
  rw [e]
  rw [← a.eta z]
  exact D.chart_full.incl (r z)

lemma of_epi (a : Bare Φ c P B) (q : Q.NL) (g : P.Graph Q f)
    (m : f.Epi) (t : ∀ z, D.chart.Tight (B z) (C z) f) : Bare Φ c Q C := by
  have w := (a.nl.tight q g).ker
  have r z := (t z).ker D.chart_law
  have b := (sat a w (r 1)).2
  let p := P.base.proj f.ker
  have epi : p.Epi := Ob.epi_proj ..
  have k : p.ker = f.ker := Ob.ker_proj w.le
  have src : f.src = p.src := g.on.src.trans w.proj.on.src.symm
  have e := Arr.outOf_comp epi src k.le
  have iso := Arr.iso_outOf m epi src k.symm
  have graph : (P.post f.ker).Graph Q (f.outOf p) :=
    w.proj.cancel_epi epi
      ⟨(Arr.src_outOf ..).trans w.proj.on.tgt, (Arr.tgt_outOf ..).trans g.on.tgt⟩
      (by rw [e]; exact g)
  refine b.of_isom q ⟨b.nl.tight q graph, iso⟩ (fun z => ⟨?_, iso⟩)
  have tp : D.chart.Tight (B z) (D.post (B z) f.ker) p := by
    unfold p
    rw [← a.eta z]
    exact D.chart_full.proj (r z)
  apply (tp.tight_pre D.chart_law epi ((Arr.src_outOf ..).trans tp.on.tgt)).mp
  rw [e]
  exact t z

public theorem closure : Bare.Closure F L Φ where
  plus := plus
  same a q e := a.of_isom q e.isom (reflexive a)
  of_mono := of_mono
  of_epi := of_epi
  pre a hx rx := (sat a hx rx).1
  post a hx rx := (sat a hx rx).2

end OAI.NumberTheory.BSD.RADCOM.Diag.BareProof

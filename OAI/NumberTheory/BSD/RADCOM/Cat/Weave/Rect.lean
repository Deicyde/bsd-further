/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Assembly

/-!
# Rectangle calculus in Weaves
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
open Arr Ob Finset
open scoped Classical
variable {C : Sheet} {ι κ : Type*} [C.Tensor] [C.Rectangle]
variable {S T : C.Weave ι}

noncomputable section

private def cutAssembly (hs : S.Good) : OAI.NumberTheory.BSD.RADCOM.WeaveAux.Assembly ι C.Cut where
  good s U := U ≤ (S.obj s).full
  unit := (S.obj ∅).full
  mul s t U V := (S.mul s t).map (U*V)
  unit_good := le_rfl
  mul_good _ _ _ := by wt
  unit_mul {s U} hu := by
    have u : S.unit.map 1 = (S.obj ∅).full := by
      rw [← full_one, ← hs.tgt_unit, ← hs.src_unit]
      exact hs.unit_iso.epi.im
    rwₒ [← u, ← map_mul_id, ← map_comp, hs.unit_mul, one_mul, map_id, inf_of_le_left hu]
  comm d _ _ := by rwₒ [← hs.comm d, map_comp, map_swap_mul]
  assoc d e f hu _ _ := by
    rwₒ [← map_mul_id, ← map_id_mul hu, ← map_comp, ← map_comp, hs.assoc d e f, mul_assoc]

private theorem exists_rect (hs : S.Good) (g : ι → C.Cut) :
    ∃ G, S.IsRect G ∧ ∀ i, g i ≤ (S.obj {i}).full → G {i} = g i := by
  obtain ⟨G, h, e, s, m⟩ := (cutAssembly hs).assemble
    (fun i => g i ⊓ (S.obj {i}).full)
    (fun _ => show _ ≤ _ from inf_le_right)
  refine ⟨G, ⟨h, e, ?_⟩, fun i hi => (s i).trans (inf_of_le_left hi)⟩
  intro dec
  cases Subsingleton.elim (Classical.typeDecidableEq ι) dec
  exact m

end
public section

theorem Good.isRect (hs : S.Good) (g : ι → C.Cut) : S.IsRect (S.rect g) := by
  rw [rect, dite_eq_left (exists_rect hs g)]
  exact (exists_rect hs g).choose_spec.1

theorem Good.rect_singleton (hs : S.Good) (g : ι → C.Cut) {i : ι}
    (hi : g i ≤ (S.obj {i}).full) : S.rect g {i} = g i := by
  rw [rect, dite_eq_left (exists_rect hs g)]
  exact (exists_rect hs g).choose_spec.2 i hi

@[wt] theorem Good.rect_le_full (hs : S.Good) (g : ι → C.Cut) (s) :
    S.rect g s ≤ (S.obj s).full :=
  (hs.isRect g).le s

theorem Good.isRect_full (hs : S.Good) : S.IsRect (fun s => (S.obj s).full) where
  le _ := le_rfl
  empty := rfl
  mul d := by rw [← full_mul, ← hs.tgt_mul, ← hs.src_mul]; exact (hs.mul_iso d).epi.im.symm

variable {G H : Finset ι → C.Cut}

namespace IsRect

theorem mono (h : S.IsRect G) (h' : S.IsRect H)
    {s : Finset ι} (le : ∀ i ∈ s, G {i} ≤ H {i}) : G s ≤ H s := by
  induction s using Finset.induction_on with
  | empty => rw [h.empty, h'.empty]
  | @insert i s hi ih =>
    rw [← singleton_union, h.mul (disjoint_singleton_left.mpr hi),
       h'.mul (disjoint_singleton_left.mpr hi)]
    exact map_mono _ (mul_le_mul' (le i (mem_insert_self ..)) (ih fun j hj =>
      le j (mem_insert_of_mem hj)))

theorem eq (h : S.IsRect G) (h' : S.IsRect H)
    {s : Finset ι} (e : ∀ i ∈ s, G {i} = H {i}) : G s = H s :=
  (h.mono h' fun i hi => (e i hi).le).antisymm (h'.mono h fun i hi => (e i hi).ge)

theorem eq_rect (h : S.IsRect G) (hs : S.Good) {g : ι → C.Cut}
    {s : Finset ι} (e : ∀ i ∈ s, G {i} = g i) :
    G s = S.rect g s :=
  h.eq (hs.isRect g) fun i hi =>
    (e i hi).trans (hs.rect_singleton g (by rw [← e i hi]; exact h.le _)).symm

theorem tensor (h : S.IsRect G) (h' : T.IsRect H)
    (hs : S.Good) (ht : T.Good) :
    (S*T).IsRect (fun s => G s * H s) where
  le s := Cut.mul_le_full (h.le s) (h'.le s)
  empty := by rw [h.empty, h'.empty, mul_obj, full_mul]
  mul d := by
    have := h.le
    have := h'.le
    rwₒ [h.mul d, h'.mul d, mul_mul_map, map_comp, map_interchange, map_mul_cut]

theorem inf [C.PureRects] (h : S.IsRect G) (h' : S.IsRect H)
    (hs : S.Good) :
    S.IsRect (fun s => G s ⊓ H s) where
  le s := inf_le_left.trans (h.le s)
  empty := by rw [h.empty, h'.empty, inf_idem]
  mul {inst s t} d := by
    rwₒ [h.mul d, h'.mul d,
      ← (hs.mul_iso d).mono.map_inf, Cut.mul_inf_mul_cut (h.le s) (h'.le s) (h.le t) (h'.le t)]

end IsRect

omit [C.Rectangle] in
theorem Hom.iso_empty {F : Finset ι → C.Arr} (h : S.Hom T F) (hs : S.Good) (ht : T.Good) :
    (F ∅).Iso :=
  h.iso hs ht (by simp)

theorem Hom.map_isRect {F : Finset ι → C.Arr} (h : S.Hom T F) (hs : S.Good) (ht : T.Good)
    (hg : S.IsRect G) :
    T.IsRect (fun s => (F s).map (G s)) where
  le s := by have := h.typed; wt
  empty := by
    rw [hg.empty, ← h.src, ← h.tgt]
    exact (h.iso_empty hs ht).epi.im
  mul d := by
    have := hg.le
    have := h.typed
    rwₒ [hg.mul d, ← map_comp, h.mul d, map_comp, map_mul_cut]

namespace Good
variable {g g' : ι → C.Cut} {s : Finset ι}

theorem rect_mono (hs : S.Good)
    (hg : ∀ i ∈ s, g i ≤ g' i)
    (hg' : ∀ i ∈ s, g' i ≤ (S.obj {i}).full) :
    S.rect g s ≤ S.rect g' s :=
  (hs.isRect g).mono (hs.isRect g') fun i hi => by
    rw [hs.rect_singleton g' (hg' i hi), hs.rect_singleton g ((hg i hi).trans (hg' i hi))]
    exact hg i hi

theorem rect_congr (hs : S.Good)
    (hg : ∀ i ∈ s, g i ≤ (S.obj {i}).full)
    (e : ∀ i ∈ s, g i = g' i) :
    S.rect g s = S.rect g' s :=
  (hs.isRect g).eq_rect hs fun i hi => (hs.rect_singleton g (hg i hi)).trans (e i hi)

theorem rect_full_of (hs : S.Good)
    (hg : ∀ i ∈ s, g i = (S.obj {i}).full) :
    S.rect g s = (S.obj s).full :=
  (hs.isRect_full.eq_rect hs fun i hi => (hg i hi).symm).symm

theorem rect_inf [C.PureRects] (hs : S.Good)
    (hg : ∀ i ∈ s, g i ≤ (S.obj {i}).full)
    (hg' : ∀ i ∈ s, g' i ≤ (S.obj {i}).full) :
    S.rect (fun i => g i ⊓ g' i) s = S.rect g s ⊓ S.rect g' s := by
  symm
  apply ((hs.isRect g).inf (hs.isRect g') hs).eq_rect hs
  intro i hi
  rw [hs.rect_singleton g (hg i hi), hs.rect_singleton g' (hg' i hi)]

end Good
end
end OAI.NumberTheory.BSD.RADCOM.Sheet.Weave

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Raw
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Charge
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Existence
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Extend
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Natural

/-!
# PP categories: passage to abelization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {Q : Shape} {C D E R : Sheet}

namespace Generators
open Ob Arr Slice Abel

structure Law (j : C.Map D) (H K : D.Map E) [H.PP] [K.PP]
    (a : C.Ob → E.Arr) : Prop where
  on (X) : j.Dom X → (a X :ₒ H.ob (j.ob X) ⟶ K.ob (j.ob X))
  natural (f : C.Arr) : j.Dom f.src → j.Dom f.tgt →
    K.arr (j.arr f) ⊚ a f.src = a f.tgt ⊚ H.arr (j.arr f)
  cuts (X) : j.Dom X → ∀ U, U ≤ (j.ob X).full →
    (a X).map (H.cut U) ≤ K.cut U

variable {j : C.Map D} {H K : D.Map E} [H.Total] [K.Total] [H.PP] [K.PP]

variable {a : C.Ob → E.Arr} (h : Law j H K a)
include h

lemma extend [D.Reg] [j.Spans] :
    ∃ η : H.Trans K, ∀ X, j.Dom X → η.app (j.ob X) = a X :=
  let ⟨η, eq, _⟩ := extend_of h.on h.natural h.cuts
  ⟨η, eq⟩

end Generators


namespace Generated
variable {c : Rep Q C} (g : Generated c)
    (j : C.Map D) [j.Total] [j.PP] [j.Spans]
    {F G : D.Map E} [F.Total] [G.Total] [F.PP] [G.PP]

include g

lemma trans_abel [D.Reg] [j.Embeds]
    {m} (h : ((c.map j).map F).Hom ((c.map j).map G) m) :
    ∃ η : F.Trans G, ∀ x, η.app ((c.map j).ob x) = m x := by
  obtain ⟨θ,a⟩ := g.trans (F := F.comp j) (G := G.comp j) h
  have l : Generators.Law j F G θ.app := {
    on X _ := θ.on X
    natural f _ _ := θ.natural' f (by simp) (by simp)
    cuts X d U hu := by
      obtain ⟨V,hv,rfl⟩ := Map.CutSurj.cut_surj X d U hu
      exact g.pres θ X (by simp) V hv
  }
  obtain ⟨η,t⟩ := Generators.extend l
  exact ⟨η,fun x => (t _ (by simp)).trans (a x)⟩

omit [j.PP] in
lemma trans_ext_abel
    {η θ : F.Trans G} (h : ∀ x, η.app ((c.map j).ob x) = θ.app ((c.map j).ob x)) :
    η = θ := by
  have e : η.pre j = θ.pre j := g.trans_ext h
  exact Sheet.Abel.trans_ext j fun X _ => congrArg (fun t => t.app X) e

end Generated

def times (k : ℝ) (q : C.Charge) : C.Charge where
  eval U := k * q U
  zero := by rw [q.zero, mul_zero]
  val U V := by rw [← mul_add, q.val, mul_add]
  map f U hu := by rw [← mul_add, q.map f hu]

lemma Rep.Valid.pres_cost [C.Length] [D.Length] {c : Rep Q C} (h : c.Valid) (F : C.Map D)
    [F.Total] [F.PP] [F.LengthPreserving] (t) :
    (c.map F).cost t = c.cost t := by
  rw [h.cost_map_cut F 1, one_mul]
  intro _ _ hu
  rw [one_mul]; exact F.len_cut (by simp) hu

namespace Raw

variable [C.Length] [D.Ab] [D.Length] {c : Rep Q C}
    (j : C.Map D) [j.Total] [j.PP] [j.Spans] [j.Embeds] [j.LengthPreserving]

lemma factor [E.Length] (g : Generated c) (F : D.Map E) [F.Total] [F.PP]
    {k} (h : ∀ t, ((c.map j).map F).cost t = k * c.cost t)
    (A : D.Ob) : (F.ob A).rk = k * A.rk := by
  have t : F.pullCharge (Length.charge E) = times k (Length.charge D) := by
    apply (Sheet.Abel.charge j (times k (Length.charge C))).unique
    · intro X U d hu
      rw [F.pullCharge_apply _ (j.cut_le_fullT hu)]
      exact g.scale (F := F.comp j) h hu
    · intro X U d hu
      exact congrArg (k * ·) (j.len_cut d hu)
  have a := F.obj_pullCharge (Length.charge E) A
  rw [t] at a
  exact a.symm

lemma free [R.Length] [j.StrictAdd] {e : Rep Q R} (h : Raw e c)
    (inj : Function.Injective j.ob) : Free e (c.map j) where
  valid := h.valid.map _
  spans S := by
    obtain ⟨A,_,P,i,p,t⟩ := j.presents S
    obtain ⟨X,rfl⟩ := h.bij.2 A
    have o (Y) : (c.map j).obj Y = j.ob (c.obj Y) := by
      induction Y with
      | leaf => simp
      | plus _ _ ih jh => rw [Rep.obj, ih, jh, Rep.obj, j.ob_plusT]
    exact ⟨X,P,i,p,by rw [o]; exact t⟩
  extend {E} _ _ _ {d} v k costs := by
    have l : Scales c d k := ⟨h.valid, v, fun t => by rw [costs, h.cost]⟩
    obtain ⟨G,_,_,_,rfl⟩ := h.extend l
    obtain ⟨F,ft,fp,t⟩ := Sheet.Abel.extend j G inj.injOn (by simp)
    have r : (c.map j).map F = c.map G := by
      apply Rep.ext
      · funext x; exact t.ob _ (by simp)
      · funext x y p; exact t.arr _ (by simp) (by simp)
    exact ⟨F,ft,fp,r,factor j h.toGenerated F fun t => r ▸ l.cost t⟩
  trans _ _ := h.toGenerated.trans_abel j
  trans_ext := h.toGenerated.trans_ext_abel j

end Raw

lemma Braid.Strict.map [Monoid Q.Lane] {M : Braid Q}
    [C.Tensor] [D.Tensor] {c : Rep Q C} (s : M.Strict c)
    (j : C.Map D) [j.Total] [j.Sym] [j.StrictMul] :
    M.Strict (c.map j) where
  one := by rw [Rep.map_ob, s.one, j.ob_one]
  mul _ _ := by simp [s.mul, j.ob_mulT]
  left _ _ _ _ := by rw [Rep.map_arr, s.left, j.arr_mulT, j.arr_idT]; rfl
  right _ _ := by rw [Rep.map_arr, s.right, j.arr_mulT, j.arr_idT]; rfl
  swap _ _ := by rw [Rep.map_arr, s.swap, j.arr_swapT]; rfl

variable [R.Length] {e : Rep Q R}

section
variable [C.Length] [C.Ranked] {c : Rep Q C}

lemma Raw.abel (h : Raw e c) :
    ∃ (B : Sheet) (_ : B.Ab) (_ : B.Length) (_ : B.Ranked)
      (j : C.Map B) (_ : j.Total) (_ : j.PP) (_ : j.LengthPreserving),
      Free e (c.map j) := by
  obtain ⟨B,ab,j,t,p,_,_,_,i⟩ := Sheet.Abel.abel C
  obtain ⟨l,pres⟩ := Sheet.Abel.length j
  exact ⟨B,ab,l, Sheet.Abel.ranked j,j,t,p,pres,h.free j i⟩

lemma Raw.result [Monoid Q.Lane] {M : Braid Q}
    (h : Raw e c) [C.Tensor] [C.Rectangle] [C.PureRects] [C.ProductLength]
    (s : M.Strict c) :
    ∃ (B : Sheet) (_ : B.Ab) (_ : B.Length) (_ : B.Ranked)
      (_ : B.Tensor) (_ : B.Rectangle) (_ : B.Biexact) (_ : B.ProductLength)
      (b : Rep Q B), Free e b ∧ M.Strict b := by
  obtain ⟨B,ab,t,r,_,j,_,_,_,_,_,_,_,_,_,i,exact'⟩ := Sheet.Abel.tensor C
  have be := exact' inferInstance
  obtain ⟨l,_⟩ := Sheet.Abel.length j
  exact ⟨B,ab,l, Sheet.Abel.ranked j,t,r,be, Sheet.Abel.product_length j,
    c.map j, h.free j i, s.map j⟩

end

end OAI.NumberTheory.BSD.RADCOM.C06.PP

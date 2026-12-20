/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkedFlag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor

/-!
# Stack grading in tensor products
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

variable [C.Tensor] (Y : C.Ob)

section Right

theorem linked_tensorRight :
    Map.LinkedStack s (s.tensorRight Y)
      (fun i => Y.tensorRight.link (s.part i)) (Y.tensorRight.link s.total) where
  part_src _ := Map.src_link _ trivial
  part_tgt _ := Map.tgt_link _ trivial
  src := Map.src_link _ trivial
  tgt := Map.tgt_link _ trivial
  arr_inc i := Y.tensorRight.link_arr (s.inc_on i) trivial trivial

variable [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]

theorem tensorRight_box_rFlag (y : Y.Flag) :
    (s.tensorRight Y).boxFlag (fun i => (s.part i).rFlag Y y) = s.total.rFlag Y y :=
  atCut_ext fun r => by
    rw [atCut_boxFlag]
    refine Eq.trans ?_ (s.total.atCut_rFlag Y y r).symm
    have h := s.tensorRight_box Y (fun i => le_rfl) (y.atCut_le r)
    rw [box_full] at h
    exact (congrArg _ (funext fun i => (s.part i).atCut_rFlag Y y r)).trans h

variable (x : s.total.Flag) (y : Y.Flag)

variable [LinearOrder ι]

theorem tensorRight_graded_lFlag :
    (s.tensorRight Y).gradedFlag (s.total.lFlag Y x) = s.total.lFlag Y (s.gradedFlag x) := by
  let : C.FlatRects := ProductLength.flatRects
  rw [← Ob.link_tensorRight_flagTo, ← Ob.link_tensorRight_flagTo]
  exact ((s.linked_tensorRight Y).flag_graded Y.scale_tensorRight x).symm

end Right

section Left

theorem linked_tensorLeft :
    Map.LinkedStack s (s.tensorLeft Y)
      (fun i => Y.tensorLeft.link (s.part i)) (Y.tensorLeft.link s.total) where
  part_src _ := Map.src_link _ trivial
  part_tgt _ := Map.tgt_link _ trivial
  src := Map.src_link _ trivial
  tgt := Map.tgt_link _ trivial
  arr_inc i := Y.tensorLeft.link_arr (s.inc_on i) trivial trivial

variable [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]

theorem tensorLeft_chargeFlag (r : ι → ℝ) :
    (s.tensorLeft Y).chargeFlag r = Y.rFlag s.total (s.chargeFlag r) := by
  let : C.FlatRects := ProductLength.flatRects
  exact ((s.linked_tensorLeft Y).flag_charge Y.scale_tensorLeft r).symm.trans
    (Y.link_tensorLeft_flagTo s.total _)

variable (x : s.total.Flag) (y : Y.Flag)

variable [LinearOrder ι]

theorem tensorLeft_graded_rFlag :
    (s.tensorLeft Y).gradedFlag (Y.rFlag s.total x) = Y.rFlag s.total (s.gradedFlag x) := by
  let : C.FlatRects := ProductLength.flatRects
  rw [← Ob.link_tensorLeft_flagTo, ← Ob.link_tensorLeft_flagTo]
  exact ((s.linked_tensorLeft Y).flag_graded Y.scale_tensorLeft x).symm

end Left

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack

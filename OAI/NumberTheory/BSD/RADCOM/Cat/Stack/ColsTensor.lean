/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Compare

/-! Tensoring columns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}
open scoped Classical


namespace Ob
open Arr
variable [C.Tensor] (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]

theorem tensorJoin_eq :
    X.tensorJoin Y ι κ = ((X.colsStack ι).tensor (Y.colsStack κ)).compare ((X * Y).colsStack (ι × κ)) := by
  rw [Stack.compare_eq_lift]; rfl

@[simp, wt] theorem iso_tensorJoin : (X.tensorJoin Y ι κ).Iso := by
  rw [tensorJoin_eq]; exact Stack.iso_compare _ _ rfl

theorem pr_tensorJoin (i : ι) (j : κ) :
    ((X * Y).colsStack (ι × κ)).pr (i,j) ⊚ X.tensorJoin Y ι κ =
      (X.colsStack ι).pr i * (Y.colsStack κ).pr j := by
  rw [tensorJoin_eq, Stack.pr_compare]
  · rfl
  · rfl

theorem tensorJoinRight_eq :
    X.tensorJoinRight Y ι = ((X.colsStack ι).tensorRight Y).compare ((X * Y).colsStack ι) := by
  rw [Stack.compare_eq_lift]; rfl

@[simp, wt] theorem iso_tensorJoinRight : (X.tensorJoinRight Y ι).Iso := by
  rw [tensorJoinRight_eq]; exact Stack.iso_compare _ _ rfl

theorem pr_tensorJoinRight (i : ι) :
    ((X * Y).colsStack ι).pr i ⊚ X.tensorJoinRight Y ι =
      (X.colsStack ι).pr i * Y.id := by
  rw [tensorJoinRight_eq, Stack.pr_compare]
  · rfl
  · rfl

theorem tensorJoinLeft_eq :
    X.tensorJoinLeft Y κ = ((Y.colsStack κ).tensorLeft X).compare ((X * Y).colsStack κ) := by
  rw [Stack.compare_eq_lift]; rfl

@[simp, wt] theorem iso_tensorJoinLeft : (X.tensorJoinLeft Y κ).Iso := by
  rw [tensorJoinLeft_eq]; exact Stack.iso_compare _ _ rfl

theorem pr_tensorJoinLeft (j : κ) :
    ((X * Y).colsStack κ).pr j ⊚ X.tensorJoinLeft Y κ =
      X.id * (Y.colsStack κ).pr j := by
  rw [tensorJoinLeft_eq, Stack.pr_compare]
  · rfl
  · rfl

variable {X' Y' : C.Ob} {f g : C.Arr}

theorem tensorJoin_natural (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') :
    X'.tensorJoin Y' ι κ ⊚ (f.cols ι * g.cols κ) =
      (f*g).cols (ι × κ) ⊚ X.tensorJoin Y ι κ := by
  rw [tensorJoin_eq, tensorJoin_eq, Arr.cols_eq ι hf, Arr.cols_eq κ hg,
    Arr.cols_eq _ (hf.mul hg)]
  unfold colsMap
  rw [← Stack.tensor_diag]
  · apply Stack.compare_diag <;> rfl
  · exact fun _ => hf
  · exact fun _ => hg

variable [C.Rectangle]

variable {U V : C.Cut}

theorem map_rowsTensor_of_square {ι' κ' : Type*} [Finite ι'] [Finite κ'] {m : C.Arr}
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full)
    (sq : X'.tensorJoin Y' ι' κ' ⊚ (f*g) = m ⊚ X.tensorJoin Y ι κ) :
    m.map (X.rowsTensor Y ι κ U V) = X'.rowsTensor Y' ι' κ' (f.map U) (g.map V) := by
  rw [rowsTensor, ← map_comp, ← sq, map_comp, map_mul_cut hu hv, rowsTensor]

theorem map_cols_rowsTensor (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y')
    (hu : U ≤ (X.cols ι).full) (hv : V ≤ (Y.cols κ).full) :
    ((f*g).cols (ι × κ)).map (X.rowsTensor Y ι κ U V) =
      X'.rowsTensor Y' ι κ ((f.cols ι).map U) ((g.cols κ).map V) :=
  X.map_rowsTensor_of_square Y ι κ
    (by simpa [hf.src] using hu) (by simpa [hg.src] using hv)
    (X.tensorJoin_natural Y ι κ hf hg)

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet

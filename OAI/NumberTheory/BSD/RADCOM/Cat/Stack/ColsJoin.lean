/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sigma
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Compare

/-! Flattening columns of columns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}
open scoped Classical


namespace Ob

variable (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]

/-- Flat stack structure on the columns of columns. -/
def colsPair : C.Stack (ι × κ) :=
  ((X.cols κ).colsStack ι).prod (fun _ => X.colsStack κ) (fun _ => rfl)

@[simp, wt] theorem colsPair_total : (X.colsPair ι κ).total = (X.cols κ).cols ι := rfl
@[simp, wt] theorem colsPair_part (p) : (X.colsPair ι κ).part p = X := rfl

/-- Flatten columns of columns. -/
def colsJoin : C.Arr :=
  (X.colsPair ι κ).compare (X.colsStack (ι × κ))

theorem colsJoin_on : X.colsJoin ι κ :ₒ (X.cols κ).cols ι ⟶ X.cols (ι × κ) := ⟨rfl,rfl⟩

@[simp, wt] theorem src_colsJoin : (X.colsJoin ι κ).src = (X.cols κ).cols ι := rfl
@[simp, wt] theorem tgt_colsJoin : (X.colsJoin ι κ).tgt = X.cols (ι × κ) := rfl

@[simp, wt] theorem iso_colsJoin : (X.colsJoin ι κ).Iso :=
  (X.colsPair ι κ).iso_compare _ rfl

theorem colsJoin_inc (i : ι) (j : κ) :
    X.colsJoin ι κ ⊚ ((X.cols κ).colsStack ι).inc i ⊚ (X.colsStack κ).inc j =
      (X.colsStack (ι × κ)).inc (i,j) :=
  (X.colsPair ι κ).compare_inc (X.colsStack _) rfl (i,j)

theorem colsJoin_colsMap (f : C.Arr) :
    Y.colsJoin ι κ ⊚ (X.cols κ).colsMap (Y.cols κ) ι (X.colsMap Y κ f) =
      X.colsMap Y (ι × κ) f ⊚ X.colsJoin ι κ := by
  have h := (X.colsPair ι κ).compare_diag (X.colsStack _) (Y.colsPair ι κ)
    (Y.colsStack _) rfl rfl (fun _ => f)
  unfold colsPair at h
  rw [Stack.prod_diag] at h
  exact h

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet

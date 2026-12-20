/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Ops

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale}

/-- Operations on **emitters** (`Em`), including that tensor is compatible
with tensor on states. -/
class LatticeResults (G : Geo s) : Prop where
  -- Tensor
  val_box [EmAPI] [ProjLaw G] {A B} (x : Em G A) (y : Em G B) :
    (x ⊞ₑ y).val = x.val ⊗ₑ y.val
  box_le_box [EmAPI] [ProjLaw G] {A B} (x y : Em G A) (z w : Em G B) :
    x ⊞ₑ z ≤ y ⊞ₑ w ↔ x ≤ y ∧ z ≤ w
  fresh [EmAPI] [ProjLaw G] {A} {x : G A} {y : Em G A}
      (h : Emit x (Value.id _) y.val) (hy : 0 ≤ y) :
    size y ^ 2 + dist x y.val ^ 2 ≤ size x ^ 2

namespace Em
export LatticeResults (val_box box_le_box)
end Em

namespace Emit
export LatticeResults (fresh)
end Emit

attribute [simp]
  LatticeResults.val_box LatticeResults.box_le_box

class GradeAPI : Prop extends EmAPI where
  lattice_inst {s : Scale} (G : Geo s) : LatticeResults G

attribute [instance] GradeAPI.lattice_inst

end OAI.NumberTheory.HeckeWeil.Ent

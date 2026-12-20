/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Relates
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayWires
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Extend
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireUnique

/-!
# Universal property of a simulation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet
namespace Seed.Display
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {F}

/-- Every display factors through the simulation by a total PP map. -/
theorem Simulation.universal (h : F.Simulation) (G : Display s D) :
    ∃ (H : C.Map D) (_ : H.PP), H.Total ∧ F.Relates G H := by
  let A := h.action G
  refine ⟨A.extend, inferInstance, inferInstance, ⟨?_, ?_, ?_⟩⟩
  · intro X
    exact congrArg G.obj (h.label_obj X)
  · intro X Y f
    exact (A.extends_extend.arr (F.wire f)).trans (h.push_arr G f)
  · intro X u
    exact (A.extends_extend.cut (F.cut_full u)).trans (h.carry_cut G u)

end Seed.Display

end OAI.NumberTheory.BSD.RADCOM.Builder

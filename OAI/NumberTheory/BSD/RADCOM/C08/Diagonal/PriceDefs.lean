/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Tape
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.PriceDefs

/-!
# Tape cost and universal kernel price
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {W : Coh} {G : QGroup}

namespace Kernel

variable (T : Kernel W G)

open Classical in
/-- Normalized cost of the kernel, infinite when irrational. -/
def cost (P : Profile G) : EReal :=
  if W.Reg T.obj (T.ker P) then ↑(-W.deg T.obj (T.ker P) / T.ρ : ℝ) else ⊤

theorem cost_of_reg {P : Profile G} (h : W.Reg T.obj (T.ker P)) :
    T.cost P = ↑(-W.deg T.obj (T.ker P) / T.ρ : ℝ) :=
  ite_eq_left h

theorem cost_ne_top {P : Profile G} : T.cost P ≠ ⊤ ↔ W.Reg T.obj (T.ker P) := by
  unfold cost
  split <;> simp [*]

end Kernel

namespace Rotor
variable (R : Rotor W G)

/-- Universal kernel price on lower semicontinuous profiles.
Uses a particular tape on all profiles. -/
def price : KernelPrice G := ⟨fun w => (R.tape w).cost⟩

end Rotor
end OAI.NumberTheory.BSD.RADCOM

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Fubini
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs

/-!
# Composite ultraproduct interpretation
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}
variable {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
variable {C : Ω → Sheet} [∀ w, (C w).Length]
variable {X Y : ∀ w, (C w).Ob}
variable {A : ∀ w, (C w).Cut}
variable {f g : ∀ w, (C w).Arr}
variable [UPTheory] [∀ i, Small.{1} (κ i)] [Small.{1} ι] [Small.{1} Ω]
variable [∀ w, (C w).Reg]
local notation "W" => fubiniOn U V z
variable {D : ι → Sheet} [∀ i, (D i).Length]
variable {E : Sheet} (G : (UP U D).Map E)
variable (F : ∀ i, (UP (V i) (fun j => C (z i j))).Map (D i))
variable [∀ i, (F i).Total] [∀ i, (F i).PP] [∀ i, (F i).LengthPreserving]

variable (z C) in
/-- The joined map, flat to iterated to interpreted. -/
abbrev join : (UP W C).Map E := G.comp ((map U F).comp (fubini U V z C))

theorem join_isEquiv (hz : fubiniOn.Inj z)
    [G.PP] [G.IsEquiv] [∀ i, (F i).IsEquiv] : (join z C G F).IsEquiv := by
  have := fubini_isEquiv (C := C) (U := U) (V := V) hz
  unfold join
  infer_instance

variable (z C) {G F}

/-- Compatibility of inner, outer and flat links. -/
structure Glue (l : ∀ i, (F i).UPLink) (m : G.UPLink) (n : (join z C G F).UPLink) : Prop where
  mid : ∀ᶠ i in (U : Filter _), (l i).tgt = m.src i
  src : ∀ᶠ i in (U : Filter _), ∀ᶠ j in (V i : Filter _), n.src (z i j) = (l i).src j
  tgt : n.tgt = m.tgt
  iso : n.iso = m.iso ⊚ G.arr (arr U (fun i => (l i).iso))

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP

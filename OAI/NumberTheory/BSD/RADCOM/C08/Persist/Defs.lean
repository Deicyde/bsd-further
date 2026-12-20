/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong

variable {G : QGroup} {W V : Coh} [W.Strict] [V.Strict]

/-- Compatibility of the actions under strong map. -/
structure PreserveCore (F : Strong W V)
    (Φ : CoreAction W G) (Ψ : CoreAction V G) : Prop where
  code {A X} : Φ.Code A X → Ψ.Code (F.c.ob A) (F.g.cut X)
  tr {A X} : Φ.Core A X → ∀ z,
    Ψ.tr (F.c.ob A) (F.g.cut X) z = F.g.cut (Φ.tr A X z)

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong

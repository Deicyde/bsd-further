/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.ImageAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale}

/-- Projection along onto maps (in the sense of `Onto`). -/
class OntoResults (G : Geo s) {A B : Reg s} (p : Value A B) : Prop where
  len_inflate_zero [EmAPI] [ProjLaw G] (hp : Onto p) {y : Em G B} (hy : 0 ≤ y) :
    len (pull 0 p y) = len y

namespace Onto
export OntoResults (len_inflate_zero)
end Onto

/-- Restriction along monos (in the sense of `MonoMap`). -/
class MonoMapResults (G : Geo s) {A B : Reg s} (i : Value A B) : Prop where
  pull_eq_restrict [EmAPI] [ProjLaw G] (hi : MonoMap i) {a} {y : Em G B} (hy : anchor a ≤ y) :
    pull a i y = restrict i y
  restrict_anchor [EmAPI] [ProjLaw G] (hi : MonoMap i) (t) :
    restrict i (anchor t : Em G B) = anchor t

namespace MonoMap
export MonoMapResults (pull_eq_restrict restrict_anchor)
end MonoMap

/-- ImageAPI plus onto/mono results needed downstream. -/
class MapAPI : Prop extends ImageAPI where
  onto : ∀ {s : Scale} (G : Geo s) {A B : Reg s} (p : Value A B) [ProjLaw G] [EA G], OntoResults G p
  monoMap : ∀ {s : Scale} (G : Geo s) {A B : Reg s} (i : Value A B) [ProjLaw G] [EA G],
      MonoMapResults G i

attribute [instance] MapAPI.onto MapAPI.monoMap

end OAI.NumberTheory.HeckeWeil.Ent

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Shelf
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Actions
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Nat (Primes)

/-- Connected geometry goals (see Shelf for fields). -/
class Geometry : Prop where
  holds : ∀ (p q : Primes), p ≠ q →
    ∃ (R C : AddSubgroup (Analytic.V p)) (b : ℕ), Glacier.Shelf q R C b

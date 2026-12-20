/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Data.Nat.Prime.Defs

public section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Supply the characteristic parameter, as in RankCircuits.Place. -/
scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

end OAI.NumberTheory.BSD.RADCOM

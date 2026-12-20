/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Yard.Graded
public import OAI.NumberTheory.RankCircuits.Square.Yard.Pi
public import OAI.NumberTheory.RankCircuits.Square.WC
public import OAI.NumberTheory.RankCircuits.Square.Modify.Pi
public import OAI.NumberTheory.RankCircuits.Square.Modify.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

namespace Station

variable (z : Station)

/-- Station work curve. -/
abbrev curve : Curve z.C z.H z.roof := z.yard.modified

end Station
end OAI.NumberTheory.RankCircuits.Square

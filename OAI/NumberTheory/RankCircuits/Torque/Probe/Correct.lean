/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Port

public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.RankCircuits.Square.Station

variable (z : Station)

abbrev prismY (s : Slot) (p : HPrime) :=
  (z.changeY s p .canon .sep).range


lemma fliesBSep {p : HPrime} {A : z.branch} (ha : z.OkLocal (z.atPrime p A)) (s) :
    z.FliesB s p .sep .sep A :=
  z.flies_sep ha le_rfl le_rfl le_rfl _

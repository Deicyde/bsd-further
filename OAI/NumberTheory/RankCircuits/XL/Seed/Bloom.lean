/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Might
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Lantern
public import OAI.NumberTheory.RankCircuits.XL.Seed.Octagon

import OAI.NumberTheory.RankCircuits.XL.Seed.Seedling
import OAI.NumberTheory.RankCircuits.XL.Seed.Swoop
import OAI.NumberTheory.RankCircuits.XL.Seed.Fern
import OAI.NumberTheory.RankCircuits.XL.Seed.Treillage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

/-- Starting the lifting machine. -/
theorem octagon [Might] [Analytic.Lantern] : Octagon := by
  have := swoop.2.2
  apply Frond.octagon_of
  intro r ad
  obtain ⟨w⟩ := Facet.fern r ad
  exact ⟨w,w.realizes⟩

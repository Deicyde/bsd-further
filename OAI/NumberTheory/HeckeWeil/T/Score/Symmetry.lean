/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Score.Map

/-!
# Pulling back a score
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}

lemma sc_pull {C' : Tariff K} (Q : Price E C') {f : E → E}
    (h : ∀ {Y : Type} [Finite Y] (L : Layout E Y) (T), P.val (L.map f) T = Q.val L T)
    (hs : V.Score s) (T : X → K) :
    P.score (V.map f) s T = Q.score V s T := by
  have bid (n) (m : Marginal V n) : P.lot T s f m = Q.lot T s id m := by
    rw [lot, P.rules.vval_map, lot, View.map_id]
    exact congrArg₂ _ (h _ _) rfl
  apply le_antisymm
  · refine P.le_of_lot hs fun n hn m => ?_
    rw [bid]
    simpa using Q.lot_le hn hs id T m
  · nth_rw 1 [← V.map_id]
    refine Q.le_of_lot hs fun n hn m => ?_
    rw [← bid]
    exact P.lot_le hn hs f T m

end Price

end OAI.NumberTheory.HeckeWeil.T

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.API
import OAI.NumberTheory.HeckeWeil.T.Exact.Exists
import OAI.NumberTheory.HeckeWeil.Flats.Proof
import OAI.NumberTheory.HeckeWeil.T.Volume

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence.Schanuel

/-- Prices for the table construction and estimates for the separation argument. -/
public theorem api : API where
  toTargetAPI := by
    constructor
    intro K _ _ E _ _ _ _
    apply anchor_exists
    obtain ⟨p, h⟩ := Flats.flat (Module.finrank ℝ E) Module.finrank_pos
    refine ⟨p.pull (stdOrthonormalBasis ℝ E).repr, ?_⟩
    funext x y
    rw [TensorPrice.Price.d_pull, h]
    exact LinearIsometryEquiv.dist_map _ _ _
  toWidthAPI := inferInstance
  toScoreAPI := inferInstance
  toGetsAPI := inferInstance
  toVolAPI := inferInstance
  toStripAPI := StripAPI.of_scores

end OAI.NumberTheory.HeckeWeil.T

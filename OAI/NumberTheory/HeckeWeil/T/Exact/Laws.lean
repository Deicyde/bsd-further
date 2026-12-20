/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.HeckeWeil.T.Exact.Convert
import OAI.NumberTheory.RankCircuits.PriceGeometry.Assembly
import OAI.NumberTheory.RankCircuits.QPrice.Nonarch

open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

public theorem OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.hwAssembled :
    OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws := by
  apply Schanuel.TensorPrice.of_estimates
  intro K S _ _ p
  let q := (Convert.quote p).toUnitPrice (trivAV_ultra K)
  have hd : q.d = p.d := by
    funext a b
    change (Convert.quote p).width {a,b} = _
    rw [Convert.quote_width _ (by simp), Schanuel.TensorPrice.Price.d,
      Schanuel.TensorPrice.Raw.edge_label]
    have h : Set.range (Subtype.val : ({a,b} : Finset S) → S) =
        Set.range (fun i : Bool => if i then b else a) := by
      ext x
      simp [eq_comm]
    exact le_antisymm (p.width_mono h.le) (p.width_mono h.ge)
  rw [← hd]
  exact OAI.NumberTheory.RankCircuits.Geo.price_laws q

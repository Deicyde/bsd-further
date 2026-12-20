/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Test
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Sync
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Subgroup
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncInit
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncProof
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Reduction to exchangeably alignable groups
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split


private theorem unitary_compact (A : Type) [NormedRing A] [StarRing A] [CStarRing A]
    [ProperSpace A] : CompactSpace (unitary A) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : A) 1).of_isClosed_subset isClosed_unitary ?_
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Exchange.norm_unit (⟨a, ha⟩ : unitary A)

@[expose] public def AlignSplitting (C : Sheet) [C.Tensor] [C.Length] [C.Ranked] : Prop :=
  ∀ (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K],
    Bi K → Exchange.Alignable K →
    ∀ {X : C.Ob}, 0 < X.rk → ∀ L : Label (X * X).End K, L.IsCocycle →
      ∃ M : Label X.End K, L.Splits M

public theorem reduce (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] (h : AlignSplitting C) : RepSplitting C := by
  constructor
  intro G _ _ _ _ _ _ _ V _ _ _ ψ hc hinj X hx L hL
  let := TopologicalSpace.metrizableSpaceMetric G
  borelize (V →L[ℝ] V)
  let f : G →* unitary (V →L[ℝ] V) :=
    Unitary.linearIsometryEquiv.symm.toMonoidHom.comp ψ
  have e : MeasurableEmbedding f := by
    refine Continuous.measurableEmbedding ?_
      (Unitary.linearIsometryEquiv.symm.injective.comp hinj)
    exact continuous_induced_rng.mpr (continuous_clm_apply.mpr hc)
  let := unitary_compact (V →L[ℝ] V)
  apply of_group_embedding f e hx
  exact h (unitary (V →L[ℝ] V)) ⟨Exchange.u_dist_left, Exchange.u_dist_right⟩
    Exchange.unitary_alignable hx _ (cocycle_map _ e.measurable hL)

end OAI.NumberTheory.BSD.RADCOM.Split

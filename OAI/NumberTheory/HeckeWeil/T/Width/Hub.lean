/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Width.Basic

/-!
# Widths and distances for the cloud embedding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor

lemma dist_hub (u v : ℝ) : dist (hub u) (hub v) = |u - v| := by
  simp [hub, Real.dist_eq]

lemma norm_hub (u : ℝ) : ‖hub u‖ = |u| := by simp [hub]

lemma dist_cloud (r : ℝ) (x y : Plane) :
    dist (cloud r x) (cloud r y) = |r| * dist x y := by
  simp [cloud, dist_smul₀]

lemma isometry_cloud_one : Isometry (cloud 1) :=
  Isometry.of_dist_eq fun x y => by simp [dist_cloud]

namespace Width

variable [DecidableEq Site]

lemma cloud_rule (r : ℝ) (s : Finset Plane) : width (s.image (cloud r)) = |r| * width s := by
  rw [show cloud r = cloud 1 ∘ (r • ·) by ext; simp [cloud]]
  rw [← Finset.image_image, isometry isometry_cloud_one, smul]

end Width

instance : WidthAPI where
  widthRules := Width.rules
  width_cloud := Width.cloud_rule
  width_triangle := Width.triangle
  width_ball := Width.ball_site

end OAI.NumberTheory.HeckeWeil.T

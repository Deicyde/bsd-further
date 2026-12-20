/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.EmLaws
public import OAI.NumberTheory.HeckeWeil.EN.BuildEm
public import OAI.NumberTheory.HeckeWeil.EN.GradeAPI
public import OAI.NumberTheory.HeckeWeil.EN.HNState
public import OAI.NumberTheory.HeckeWeil.EN.SystemAPI
public import OAI.NumberTheory.HeckeWeil.EN.RankFusion
public import OAI.NumberTheory.HeckeWeil.EN.FunctorOps
public import OAI.NumberTheory.HeckeWeil.EN.ImageAPI
public import OAI.NumberTheory.HeckeWeil.EN.Inflate
public import OAI.NumberTheory.HeckeWeil.EN.MapAPI
public import OAI.NumberTheory.HeckeWeil.EN.Determinant

/-!
# Assemble IntegralAPI
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale} {A B : Reg s}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

lemma lattice (G : Geo s) : LatticeResults G where
  val_box := ENProof.val_box
  box_le_box := ENProof.box_le_box
  fresh := ENProof.fresh

lemma sysResults : S.Results where
  arithmetic A := arithmetic S A
  val_emHN V := val_emHN S V

lemma images (G : Geo s) (f : Value A B) [EA G] : ImageResults G f where
  emit_pull hf := ENProof.emit_pull hf
  le_push hf := ENProof.le_push hf
  pull_emit hf := ENProof.pull_emit hf
  emit_push hf := ENProof.emit_push hf
  pull_lower hf := ENProof.pull_lower hf
  push_upper hf := ENProof.push_upper hf
  pull_upper hf := ENProof.pull_upper hf
  pull_cap hf := ENProof.pull_cap hf
  push_cap hf := ENProof.push_cap hf
  pull_anchor hf := ENProof.pull_anchor hf
  push_anchor hf := ENProof.push_anchor hf
  pull_raise hf := ENProof.pull_raise hf
  push_lowering hf := ENProof.push_lowering hf
  pull_shift hf := ENProof.pull_shift hf
  pull_mono hf := ENProof.pull_mono hf
  pull_sup hf := ENProof.pull_sup hf
  push_inf hf := ENProof.push_inf hf
  pull_comp hf := ENProof.pull_comp hf
  pull_pair hf := ENProof.pull_pair hf
  pull_neg hf := ENProof.pull_neg hf
  pull_add hf := ENProof.pull_add hf
  pull_tiny hf := ENProof.pull_tiny hf
  gap_pull_push hf := ENProof.gap_pull_push hf
  gap_pull hf := ENProof.gap_pull hf
  len_pull_zero hf := ENProof.len_pull_zero hf
  val_twist hf := ENProof.val_twist hf
  twist_cap hf := ENProof.twist_cap hf
  ker_twist hf := ENProof.ker_twist hf
  port_twist hf := ENProof.port_twist hf
  sup_twist hf := ENProof.sup_twist hf

lemma miscImages (G : Geo s) [EA G] : ImageMiscResults G where
  pull_id := ENProof.pull_id
  pull_zero := ENProof.pull_zero

lemma proveOnto (G : Geo s) (p : Value A B) [EA G] : OntoResults G p where
  len_inflate_zero h := ENProof.len_inflate_zero h

lemma proveMonoMap (G : Geo s) (i : Value A B) [EA G] : MonoMapResults G i where
  pull_eq_restrict h := ENProof.pull_eq_restrict h
  restrict_anchor h := ENProof.restrict_anchor h

lemma objects (G : Geo s) [EA G] (f : Value A B) : ObjResults G f where
  ind_pullObj hf := ind_pullObj hf
  len_pullObj hf := len_pullObj hf

lemma integral [S.FullEA] (f : Value A B) : S.IntegralResults f where
  include_spec hf v X t _ := specialization S hf v X t
  determinant hf X V t ht := determinant S hf X V t ht

/-- IntegralAPI, including SysAPI and MapAPI. -/
theorem integralAPI : IntegralAPI where
  toEmAPI := emAPI
  lattice_inst := lattice
  image G _ _ f _ _ := images G f
  imageMisc G _ _ := miscImages G
  onto G _ _ p _ _ := proveOnto G p
  monoMap G _ _ i _ _ := proveMonoMap G i
  inst := sysResults
  obj G _ _ _ f := objects G f
  sys S _ _ _ f := integral S f

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.MapLimits

/-!
# Basic rules for quotient and restriction

From MapLimits: order characterizations and anchor identities for
`project` and `restrict`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {p i : Value A B}

lemma push_eq (hp : Onto p) (b) (x : Em G A) :
    push b p x = project p x ⊓ anchor b := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_push hp.quasi, le_inf_iff, project_iff hp, and_comm]

lemma pull_eq_r (hi : MonoMap i) (a) (y : Em G B) :
    pull a i y = restrict i y ⊔ anchor a := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le hi.quasi, sup_le_iff, restrict_iff hi, and_comm]

lemma push_eq_project (hp : Onto p) {b} {x : Em G A} (hx : x ≤ anchor b) :
    push b p x = project p x := by
  rw [push_eq hp, inf_eq_left.mpr (onto_bound hp hx (emit_project hp x))]

lemma pull_eq_restrict (hi : MonoMap i) {a} {y : Em G B} (hy : anchor a ≤ y) :
    pull a i y = restrict i y := by
  rw [pull_eq_r hi, sup_eq_left.mpr (mono_bound hi hy (restrict_emit hi y))]

lemma project_anchor (hp : Onto p) (t) :
    project p (anchor t : Em G A) = anchor t := by
  rw [← push_eq_project hp le_rfl, push_anchor hp.quasi]

lemma restrict_anchor (hi : MonoMap i) (t) :
    restrict i (anchor t : Em G B) = anchor t := by
  rw [← pull_eq_restrict hi le_rfl, pull_anchor hi.quasi]

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

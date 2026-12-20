/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.ReadRules

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

@[simp] lemma diff_eval (f : Value A B) (i) :
    Gate.difference f i = ((Gate.shear f).symm.trans (.swap _ _)) i := rfl

lemma difference_dist (x : G A) (f : Value A B) (y : G B) :
    dist (y ⊗ₑ x) ((Gate.difference f).act (x ⊗ₑ y)) = disp x f y := by
  rw [Gate.difference, Gate.act_trans, ← Gate.act_swap, Gate.dist_act]
  exact Gate.disp_symm ..

lemma difference_emit {x : G A} {f : Value A B} {y : G B} (h : Emit x f y) :
    (Gate.difference f).act (x ⊗ₑ y) = y ⊗ₑ x :=
  (dist_eq_zero.mp ((difference_dist ..).trans h.disp)).symm

lemma defect_nonneg (x : G A) (f : Value A B) (y : G B) :
    0 ≤ defect x f y := by
  have h := entropy_both ((Gate.difference f).act (x ⊗ₑ y))
  rw [Gate.len_act, len_tensor, ← Gate.act_trans,
    entropy_change _ (Gate.refl A) (by simp), entropy_tensor] at h
  unfold defect
  linarith

/-- Negation of a label. -/
def negGate (A : Reg s) : Gate A A := fun _ => Equiv.neg _

@[simp] lemma negGate_apply (i) (x) : negGate A i x = -x := rfl

/-- Emission controls length: apply defect nonnegativity in reverse
(the two difference readings are negatives of each other). -/
lemma len_le {x y : G A} (h : Emit x (Value.id _) y) :
    len y ≤ len x := by
  let p := Gate.difference (Value.id A)
  have d : 0 ≤ entropy (p.act (y ⊗ₑ x)) + len x := defect_nonneg y (Value.id A) x
  rw [← Gate.act_swap, ← Gate.act_trans, entropy_congr_gate _ _ p (negGate _) (by simp [p])]
    at d
  rw [difference_emit h, entropy_tensor] at d
  linarith

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

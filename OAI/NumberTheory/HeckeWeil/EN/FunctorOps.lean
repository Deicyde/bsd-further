/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Adjunction

/-!
# Functoriality and additive operations on images
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {f : Value A B}

lemma pull_comp (hf : Quasi f) {C : Reg s} {g : Value C A} (hg : Quasi g)
    (a) (y : Em G B) :
    pull a (f ∘ₑ g) y = pull a g (pull a f y) := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le (hf.comp hg), pull_le hg]
  exact and_congr_right fun h => (emit_pull hf ((Em.lower_iff ..).mpr h) g y).symm

lemma pull_pair (hf : Quasi f) {C : Reg s} {g : Value A C} (hg : Quasi g)
    (a) (y : Em G B) (z : Em G C) :
    pull a (f.pair g) (y ⊞ₑ z) = pull a f y ⊔ pull a g z := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le (hf.pair hg), sup_le_iff, pull_le hf, pull_le hg, val_box,
    tensor_in y.mem z.mem, and_and_and_comm, and_self]
  rfl

lemma pull_neg (hf : Quasi f) (a) (y : Em G B) :
    pull a (-f) y = pull a f y := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le hf.neg, pull_le hf, ← disp_eq_zero, disp_neg, disp_eq_zero]

lemma pull_add (hf : Quasi f) {g : Value A B} (hg : Quasi g)
    (a) (y : Em G B) :
    pull a (f + g) y ≤ pull a f y ⊔ pull a g y := by
  have l := (pull_le hf a _ y).mp (le_sup_left (b := pull a g y))
  have r := (pull_le hg a _ y).mp (le_sup_right (a := pull a f y))
  exact (pull_le (hf.add hg) ..).mpr ⟨l.1, l.2.add r.2⟩

lemma pull_tiny (hf : Quasi f) {g : Value A B} (h : Tiny (f - g))
    (a) (y : Em G B) :
    pull a f y = pull a g y := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le hf, pull_le (hf.of_tiny h), emit_congr (emBot _) (emTop _) h]

lemma pull_id {A : Reg s} (a) (y : Em G A) :
    pull a (Value.id _) y = y ⊔ anchor a := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le Quasi.id, sup_le_iff, Em.emit_iff, and_comm]

lemma pull_eq_anchor {A B : Reg s} {f : Value A B} (hf : Tiny f)
    (a) (y : Em G B) :
    pull a f y = anchor a := by
  refine le_antisymm ?_ (pull_lower hf.quasi ..)
  rw [pull_le_iff hf.quasi le_rfl]
  exact tiny_emit hf (emBot _) (emTop _)

lemma pull_zero {A B : Reg s} (a) (y : Em G B) :
    pull a (0 : Value A B) y = anchor a := pull_eq_anchor Tiny.zero ..

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

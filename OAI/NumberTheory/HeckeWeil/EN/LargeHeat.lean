/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.EmLaws

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

variable [EmAPI] [ProjLaw G]

lemma box_anchor (a : ℝ) :
    (anchor a : Em G A) ⊞ₑ (anchor a : Em G B) = anchor a :=
  Em.ext (by simp [val_box])

lemma split_len (x : Em G (A ×ₑ B)) : len x.port + len x.ker = len x := by
  rw [← Em.len_val, ← Em.len_val x.ker, val_port, val_ker, grade_len, Em.len_val]

lemma split_eq_of {x y : Em G (A ×ₑ B)} (h : x ≤ y)
    (hp : y.port ≤ x.port) (hk : y.ker ≤ x.ker) : x = y :=
  eq_of_len h (by rw [← split_len, ← split_len x]; exact add_le_add (len_mono hp) (len_mono hk))

section
variable {x : Em G (A ×ₑ B)} {α β : Em G A} {a b : Em G B}
variable (hl : α ⊞ₑ a ≤ x) (hu : x ≤ β ⊞ₑ b)

include hl in
lemma lower_pad : x.port ⊞ₑ a ≤ x := by
  rw [box_le] at hl ⊢
  exact ⟨port_emit x, hl.2⟩

include hl hu

lemma tag_inf' : x ⊓ (β ⊞ₑ a) = x.port ⊞ₑ a := by
  symm
  have hp : x.port ≤ β := by simpa [port_box] using port_mono hu
  apply split_eq_of
  · exact le_inf (lower_pad hl) ((box_le_box ..).mpr ⟨hp, le_rfl⟩)
  · rw [port_box]
    exact port_mono inf_le_left
  · exact (ker_mono inf_le_right).trans (by rw [ker_box, ker_box])

end

section
variable {a b : ℝ} {x : Em G (A ×ₑ B)}

lemma tag_inf (_ : a ≤ b) (hx : InCap a b x) :
    x ⊓ (anchor b ⊞ₑ anchor a) = x.port ⊞ₑ anchor a :=
  tag_inf' ((box_anchor _).le.trans hx.1) (hx.2.trans (box_anchor _).ge)

end

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

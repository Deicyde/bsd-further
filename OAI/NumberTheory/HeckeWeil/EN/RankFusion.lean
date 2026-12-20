/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Adjunction
public import OAI.NumberTheory.HeckeWeil.EN.LargeHeat

/-!
# Rank defect, fusion and intervals

With just a floor at the source or a ceiling at the target, conservation of
length on grading the graph computes a directed gap. We obtain contractivity
and related twist/metric bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {f : Value A B}

section
variable (hf : Quasi f)
include hf

lemma tk_prop (x : Em G A) (y : Em G B) :
    x ≤ (twist f x y).ker ∧ Emit (twist f x y).ker.val f y.val :=
  (tk_le hf ..).mp le_rfl

lemma len_twist (x : Em G A) (y : Em G B) :
    len (twist f x y).port + len (twist f x y).ker = len x + len y := by
  rw [split_len, ← Em.len_val, val_twist hf, Gate.len_act, len_tensor, Em.len_val, Em.len_val]

lemma pull_charge {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    gap (pull a f y) x = len y - len (twist f x y).port := by
  rw [gap_eq_sup, sup_comm, ← ker_twist hf hx]
  linarith [len_twist hf x y]

end

lemma gap_pull_push (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
    (hx : anchor a ≤ x) (hy : y ≤ anchor b) :
    gap (pull a f y) x = gap y (push b f x) := by
  rw [pull_charge hf hx, port_twist hf x hy, gap_eq]

lemma gap_pull (hf : Quasi f) (a) (y z : Em G B) :
    gap (pull a f y) (pull a f z) ≤ gap y z := by
  rw [pull_charge hf (pull_lower hf ..), gap_eq]
  apply sub_le_sub_left
    (len_mono ((le_tp hf ..).mpr
      ⟨inf_le_left, (pull_emit hf ..).trans ((Em.emit_iff ..).mpr inf_le_right)⟩))

lemma len_pull_le (hf : Quasi f) {a} {y : Em G B} (hy : anchor a ≤ y) :
    len (pull a f y) - len (anchor a : Em G A) ≤ len y - len (anchor a : Em G B) := by
  have h := gap_pull hf a y (anchor a)
  rwa [pull_anchor hf, gap_of_ge (pull_lower hf ..), gap_of_ge hy] at h

lemma len_pull_zero (hf : Quasi f) {y : Em G B} (hy : 0 ≤ y) :
    len (pull 0 f y) ≤ len y := by
  simpa using len_pull_le hf (a := 0) (y := y) (by simpa using hy)

lemma y_lel (hf : Quasi f) (x : Em G A) (y : Em G B) :
    Emit y.val (Value.inl _ _) (twist f x y).val := by
  rw [twist_in hf (emBot _)]
  have e : (Value.fst _ _ + f ∘ₑ Value.snd _ _) ∘ₑ Value.inl _ _ =
      Value.id _ + fun i _ => f i 0 := rfl
  rw [e]
  exact ⟨emit_zero ..,
    (member_self y.mem).add (tiny_emit (Tiny.const _) (emBot _) (emTop _))⟩

lemma twist_hull (hf : Quasi f) (x : Em G A) (y : Em G B) :
    twist f x y ⊔ (y ⊞ₑ x) = y ⊞ₑ (twist f x y).ker := by
  apply split_eq_of
  · exact sup_le ((le_box ..).mpr ⟨y_lel hf x y, ker_emit _⟩)
      ((box_le_box ..).mpr ⟨le_rfl, (tk_prop hf ..).1⟩)
  · exact le_trans (by rw [port_box, port_box]) (port_mono le_sup_right)
  · rw [ker_box]; exact ker_mono le_sup_left

omit [EA G] in
lemma box_len (x : Em G A) (y : Em G B) :
    len (x ⊞ₑ y) = len x + len y := by
  rw [← split_len, port_box, ker_box]

lemma sup_twist (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x)
    (y : Em G B) :
    twist f x y ⊔ (y ⊞ₑ x) = y ⊞ₑ (x ⊔ pull a f y) := by rw [twist_hull hf, ker_twist hf hx]

lemma tkp_dist (hf : Quasi f) (x u : Em G A) (y v : Em G B) :
    dist (twist f x y).port (twist f u v).port ^ 2 +
    dist (twist f x y).ker (twist f u v).ker ^ 2 ≤ dist x u ^ 2 + dist y v ^ 2 := by
  rw [← Em.dist_val, ← Em.dist_val (twist f x y).ker, val_port, val_ker, val_port, val_ker]
  apply (grade_dist ..).trans
  rw [val_twist hf, val_twist hf, Gate.dist_act, dist_sq_tensor, Em.dist_val, Em.dist_val]

lemma dist_pull (hf : Quasi f) (a) (y z : Em G B) :
    dist (pull a f y) (pull a f z) ≤ dist y z := by
  apply le_of_sq_le_sq _ dist_nonneg
  simpa [pull] using (le_add_of_nonneg_left (sq_nonneg _)).trans
    (tkp_dist hf (anchor a) (anchor a) y z)

lemma dist_push (hf : Quasi f) (b) (x z : Em G A) :
    dist (push b f x) (push b f z) ≤ dist x z := by
  apply le_of_sq_le_sq _ dist_nonneg
  simpa [push] using (le_add_of_nonneg_right (sq_nonneg _)).trans
    (tkp_dist hf x z (anchor b) (anchor b))

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

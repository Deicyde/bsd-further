/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.MapRules

/-!
# Inflation through an epi

Pull along epi is "inflation" above the floor. Get this directly from
the twist analysis, no upper caps; in particular it preserves length
relative to the floor (`len_inflate`, `len_inflate_zero`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {p : Value A B}

lemma tp_onto (hp : Onto p) (x : Em G A) (y : Em G B) :
    (twist p x y).port = y ⊓ project p x := by
  refine eq_of_forall_le_iff (fun z => ?_)
  rw [le_tp hp.quasi, le_inf_iff, project_iff hp]

lemma charge_project (hp : Onto p) {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    gap (pull a p y) x = gap y (project p x) := by
  rw [pull_charge hp.quasi hx, tp_onto hp, gap_eq]

lemma len_inflate (hp : Onto p) {a} {y : Em G B} (hy : anchor a ≤ y) :
    len (pull a p y) - len (anchor a : Em G A) = len y - len (anchor a : Em G B) := by
  rw [← gap_of_ge (pull_lower hp.quasi ..), charge_project hp le_rfl, project_anchor hp,
    gap_of_ge hy]

lemma len_inflate_zero (hp : Onto p) {y : Em G B} (hy : 0 ≤ y) :
    len (pull 0 p y) = len y := by
  simpa using len_inflate hp (a := 0) (y := y) (by simpa using hy)

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

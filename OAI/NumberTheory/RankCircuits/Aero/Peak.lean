/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Case

/-! # Replicated ledgers and held records -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero

open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


section replicate

variable {R I : Type} {P : Market R L} [Fintype I]

@[gcongr] lemma repeatBy_le {x y : Ledger P α} (h : x ≤ y) :
    repeatBy I x ≤ repeatBy I y := (repeatBy I).monotone' h

lemma repeatBy_nn {x : Ledger P α} (h : 0 ≤ x) : 0 ≤ repeatBy I x :=
  by simpa using repeatBy_le (I:=I) h

@[simp] lemma repeatBy_coin (c : ℝ) :
    repeatBy I (coin c : Ledger P α) = coin (Fintype.card I * c) := by
  simp [repeatBy_apply, ← nsmul_eq_mul]

lemma pre_repeatBy (g : β → α) (x : Ledger P α) :
    pre (fun b => g ∘ b) (repeatBy I x) = repeatBy I (pre g x) := by
  simp [repeatBy_apply, pre_pre,Function.comp_def]

end replicate


variable {P : Market S.Site L} {σ : K →+* L} {M : Mesh} {t : ℝ}

variable [Finite α] [Nonempty α] {x : Config S K α}
variable {B : Type} {f : α → B} {p q : S.Site}

lemma box_hand {u} (hu : u ∈ boxes P σ M n t x) (h : x.Holds p f) :
    Hand u (repeatBy (Fin n) (stamp P p f)) := by
  obtain ⟨_,he,_,_,rfl⟩ := hu
  rw [Set.mem_singleton_iff] at he
  rw [he]
  exact Hand.more (Hand.map ((stock_notes _).hand.free (stock_stamp ..).pos (held h)) _)

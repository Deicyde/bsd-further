/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Frost.Swatch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Real Square NumberField Module
variable {L : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
open Sharp

def dutyB (k : Kit K) (s : Stamp) (n : ℕ) (c g w : ℝ) :=
  duty s n c g (k.surcharge+w) (discFactor (s.m n) * (rdLog K / 2))

variable [Grading P] (k : Kit K) {I : Type} [Fintype I] [Nonempty I]
  [Fintype L] [Nonempty L]

/-- Lay out fresh rods in an I by L block. -/
lemma rod_block (w : ℝ) :
    ∃ (α : Type) (x : Desk P α) (f : α → I → Rod K L),
      Function.Injective f ∧ (∀ a i, Fits k w (f a i)) ∧
      C * w ≤ x.e / Nat.card I ∧ x.ht ≤ 0 := by
  obtain ⟨x,e,h⟩ := Grading.fresh (P := P) (I → L × Arch K → Tin.X w)
  refine ⟨_,x,fun a i => Tin.embed (k.coord L) w (a i),
    fun _ _ eq => funext fun i => Tin.injective _ _ (congrFun eq i),
    fun a i j => (Tin.box_embed _ w (a i) j).abs.le,?_,h.le⟩
  rw [e,Nat.card_fun,Nat.card_fun,Nat.cast_pow,Nat.cast_pow,
    log_pow,log_pow,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Nat.card_pos).ne']
  simp only [Tin.X,Fintype.card_prod,Fintype.card_fin,Arch,Nat.card_eq_fintype_card,Embeddings.card,
    Nat.cast_mul]
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left (Tin.log_side_lo w) (by positivity)

end OAI.NumberTheory.RankCircuits.Frost

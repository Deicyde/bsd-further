/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Frost.Mark
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Desk

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Flow (Ctx)

section
variable {F : Flow} [Flow.Laws F] {I : Type} [Fintype I]

lemma subarray (c : Ctx F) (f : c.Ω → I → A) :
    c.ent f ≤ ∑ i, c.ent (fun a => f a i) := by
  classical
  have go (s : Finset I) :
      c.ent (fun a (i : s) => f a i) ≤ ∑ i ∈ s, c.ent (fun a => f a i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (c.ent_mono (g := fun _ => ()) (fun _ _ _ => funext (by simp))).trans_eq
        (c.ent_const ())
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply le_trans _ (add_le_add le_rfl ih)
      apply le_trans _ (c.ent_pair_le ..)
      refine c.ent_mono fun a b h => funext ?_
      rintro ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩
  apply le_trans _ (go Finset.univ)
  exact c.ent_mono fun _ _ h => funext fun i => congrFun h ⟨i,Finset.mem_univ _⟩

end

variable [AddCommGroup A] {r : Mark P A} {R : A → Prop}

/-- A blocked signal. -/
structure Load (r : Mark P A) (R : A → Prop) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  α : Type
  x : Desk P α
  f : α → I → A
  tag : ∀ i, r.check x (fun a => f a i)
  bound : ∀ i a, R (f a i)

namespace Load
attribute [instance] finite nonempty
variable (b : Load r R)

def floor : ℝ := b.x.H b.f / Nat.card b.I
def price : ℝ := b.x.ht / Nat.card b.I

end Load

end OAI.NumberTheory.RankCircuits.Frost

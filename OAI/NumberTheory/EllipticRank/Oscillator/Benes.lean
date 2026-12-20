/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic
import OAI.NumberTheory.EllipticRank.XTR.Lookup.Bisect

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly.Benes
open Equiv XTR.Lookup

abbrev Box (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- Identity or one fixed XOR, pointwise. -/
def Layer (p : Perm (Box n)) : Prop :=
  ∃ z : Box n, ∀ x, p x = x ∨ p x = fun i => z i ^^ x i

theorem of_agree (p : Perm (Box n)) (i : Fin n)
    (e : ∀ x j, j ≠ i → p x j = x j) : Layer p := by
  refine ⟨fun j => decide (j = i), fun x => ?_⟩
  by_cases h : p x i = x i
  · exact .inl (funext (fun j => if a : j = i then by rw [a,h] else e _ _ a))
  · right
    funext j
    by_cases g : j = i
    · subst j
      simp
      revert h; cases p x i <;> cases x i <;> simp
    · simp [g,e x j g]

def Tail (k : ℕ) (p : Perm (Box n)) : Prop := ∀ x i, k ≤ i.val → p x i = x i

theorem peel (k : Fin n) (p : Perm (Box n)) (h : Tail (k.val+1) p) :
    ∃ l r, Layer l ∧ Layer r ∧ Tail k.val (r*p*l) := by
  let X := {j // j ≠ k} → Bool
  -- Use the same two-colour matching as in the address lookup.
  let c : Bool ≃ B := Fintype.equivOfCardEq (by simp [B])
  let e : Box n ≃ X × B :=
    (funSplitAt k Bool).trans ((prodComm ..).trans ((Equiv.refl X).prodCongr c))
  let back (z : X → B) : Perm (Box n) := e.symm.permCongr (Bisect.toggle z)
  have work z x : e (back z x) = Bisect.toggle z (e x) := e.apply_symm_apply _
  have agree z x j (a : j ≠ k) : back z x j = x j :=
    congrFun (congrArg Prod.fst (work z x)) ⟨j,a⟩
  obtain ⟨l,r,b⟩ := Bisect.pairing (e.permCongr p)
  refine ⟨back l,back r,of_agree _ _ (agree l),of_agree _ _ (agree r), fun x i hi => ?_⟩
  change back r (p (back l x)) i = x i
  by_cases a : i = k
  · subst i
    apply c.injective
    change (e (back r (p (back l x)))).2 = (e x).2
    rw [work]
    exact b (e x)
  · rw [agree _ _ _ a,h _ _ (by omega),agree _ _ _ a]

theorem Layer.inv {p : Perm (Box n)} (a : Layer p) : Layer p⁻¹ := by
  obtain ⟨z,g⟩ := a
  refine ⟨z,fun x => ?_⟩
  specialize g (p⁻¹ x)
  rw [show p (p⁻¹ x) = x from p.apply_symm_apply x] at g
  rcases g with g | g
  · exact .inl g.symm
  · right
    funext i
    exact (by simp : p⁻¹ x i = (z i ^^ (z i ^^ p⁻¹ x i))).trans
      (congrArg (fun y => z i ^^ y i) g.symm)

/-- Reach a tail-fixing permutation by XOR layers. -/
theorem path (k) (hk : k ≤ n) (p : Perm (Box n)) (h : Tail k p) :
    ∃ a : ℕ → Perm (Box n), a 0 = 1 ∧ a (2*k) = p ∧
      ∀ j < 2*k, ∃ g, Layer g ∧ a (j+1) = g * a j := by
  induction k generalizing p with
  | zero =>
    refine ⟨fun _ => 1,rfl,?_,by simp⟩
    exact Equiv.ext fun x => funext fun i => (h x i (Nat.zero_le _)).symm
  | succ k ih =>
    obtain ⟨l,r,hl,hr,d⟩ := peel ⟨k,hk⟩ p h
    obtain ⟨a,b,e,w⟩ := ih (by omega) _ d
    refine ⟨fun j => if j = 0 then 1 else if j < 2*(k+1) then a (j-1) * l⁻¹ else p,
      by simp, by simp, fun j hj => ?_⟩
    dsimp only
    rw [ite_eq_right (show j+1 ≠ 0 by omega),ite_eq_left hj]
    by_cases z : j = 0
    · subst j; exact ⟨_,hl.inv,by rw [ite_eq_left (by omega),ite_eq_left rfl]; simp [b]⟩
    rw [ite_eq_right z]
    split_ifs
    · obtain ⟨g,s,t⟩ := w (j-1) (by omega)
      exact ⟨g,s,by rw [show j+1-1 = j-1+1 by omega,t,mul_assoc]⟩
    · exact ⟨_,hr.inv,by rw [show j-1 = 2*k by omega,e]; simp⟩

end OAI.NumberTheory.RankCircuits.Butterfly.Benes

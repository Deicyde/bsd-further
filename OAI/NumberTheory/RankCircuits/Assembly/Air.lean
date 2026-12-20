/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Deliver
public import OAI.NumberTheory.RankCircuits.Collision.Compass
public import OAI.NumberTheory.RankCircuits.EC.Cos

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Collision Window Classical


variable {S T : Set Nat.Primes} (h : S ⊆ T) {θ : Nat.Primes → ℝ}
variable {r K : ℝ} {G : Gear r}

def divert (h : S ⊆ T) (R : Tracks T θ) : Tracks S θ :=
  ⟨fun p i => R.rail p (h i)⟩

lemma Budget.divert {R : Tracks T θ} (b : Budget G R K) :
    Budget G (divert h R) K := by
  intro I E _ _ L l
  have t : L.Legal T :=
    { l with prime := h l.prime, edges := fun a => ⟨h (l.edges a).1,(l.edges a).2⟩ }
  have e : L.reward (Assembly.divert h R) = L.reward R := by
    apply Finset.sum_congr rfl
    intro a _
    have s := (l.edges a).1
    rw [Strip.reward,Tracks.strip,dite_eq_left s,
      Strip.reward,Tracks.strip,dite_eq_left (h s)]
    rfl
  rw [Layout.Bound,e]
  exact b L t

lemma Budgets.divert (b : Budgets T θ r) (h : S ⊆ T) :
    Budgets S θ r := by
  intro G
  obtain ⟨R,k,p,u⟩ := b G
  exact ⟨_,k,p,u.divert h⟩


def AirBudget (z : Archive) :=
  Budgets (airspace z) z.E.θ z.rankR

lemma AirBudget.tests {z : Archive} (b : AirBudget z)
    (T : Set Nat.Primes) (ht : Tᶜ.Finite) :
    ∃ S ⊆ T, Sᶜ.Finite ∧ CellTests S z.E.θ z.E.r := by
  refine ⟨airspace z ∩ T, Set.inter_subset_right, ?_, ?_⟩
  · have e : airspace z = (z.E.bad : Set Nat.Primes)ᶜ := rfl
    rw [e,Set.compl_inter,compl_compl]
    exact z.E.bad.finite_toSet.union ht
  · exact (Budgets.divert b Set.inter_subset_left).deliver z.rankR_pos _ le_rfl

theorem sharp_air (z : Archive) (p : Nat.Primes) (hp : p ∉ z.E.bad) :
    Real.sin (z.E.θ p) ≠ 0 := by
  have t := (z.E.clean_good p hp).hasse_cos
  intro h
  have e := Real.sin_sq_add_cos_sq (z.E.θ p)
  rw [h] at e
  have c : Real.cos (z.E.θ p) = 1 ∨ Real.cos (z.E.θ p) = -1 :=
    (sq_eq_sq_iff_eq_or_eq_neg ..).mp (by linarith only [e])
  have i := p.prop.irrational_sqrt

  rcases c with c | c <;> rw [c] at t
  · exact i ⟨(z.E.tr p : ℚ) / 2,by push_cast; linarith only [t]⟩
  · exact i ⟨-(z.E.tr p : ℚ) / 2,by push_cast; linarith only [t]⟩

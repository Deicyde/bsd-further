/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Account

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open Window MeasureTheory

open Classical

variable {A : Set Nat.Primes} {θ : Nat.Primes → ℝ} {R : Tracks A θ}
variable {r K U D c : ℝ} {G : Gear r} {S : Scene} {d : Recipe}

private theorem layout (hr : 0 < r) (hk : 1 ≤ K) (b : Budget G R K)
    (hs : Scenario G K S d U D c) (e : Return)
    (hp : e.p ∈ A) (hl : 100 * (U+1) < logp e.p)
    (ha : e.Accurate θ S.X U) :
    LayoutBound A θ S.X U D c e.gap := by
  refine ⟨R, ?_⟩
  intro n x hx sep t a
  let m : ℝ := 20 / (n+1)
  have hm : 0 < m := by unfold m; positivity
  let cells (i : Fin (n+1)) : Cell := ⟨x i,a i,m,hm⟩
  let P : Picture (Fin (n+1)) A := {
    S := S, t := t, d := d, e := e, U := U, C := cells
    jitter_ok := hs.regime.hj
    inside := hx
    apart := sep.spaced
    avoid := sep.avoid
    span := hl
    prime := hp }
  have hn : P.M = 20 := by
    change ∑ _ : Fin (n+1), m = 20
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one,m]
    field_simp
  apply le_of_mul_le_mul_left _ (mul_pos hm hm)
  have eq : (Finset.univ : Finset (Fin (n+1))).offDiag =
      (Finset.univ ×ˢ Finset.univ).filter (fun i => i.1 ≠ i.2) := by ext; simp
  refine le_trans ?_ ((P.account hr hs hn ha hk b).trans ?_)
  · rw [eq,Finset.sum_filter,Finset.sum_product,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij,ne_eq,not_false_eq_true,ite_true,ite_false,Picture.pair,P,cells,mul_add]
      exact le_rfl
  · change D * (∑ _ : Fin (n+1), m^2) ≤ _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

theorem Scenario.deliver (hs : Scenario G K S d U D c) (hr : 0 < r)
    (hk : 1 ≤ K) (b : Budget G R K) :
    CellBound A θ S.X U D c := by
  let a := 1 / exp (U/2+12*S.X)
  have hp : 0 < a := by unfold a; positivity
  refine ⟨max (100*(U+1)) (U/2+12*S.X), a^2, by positivity, ?_⟩
  intro p hA hl k hK hc
  let e : Return := ⟨p,k,hK⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  refine layout hr hk b hs e hA h₁ ?_
  constructor
  · rw [exp_neg]
    have : U/2+12*S.X ≤ e.gap :=
      le_trans (by cash [logp_pos p, show p=e.p from rfl]) e.large
    cash [exp_le_exp.mpr this, exp_pos (U/2+12*S.X)]
  · change √(1+cos (2*k*θ p)) ≤ _
    have hsqrt : √(1+cos (2*k*θ p)) ≤ a := by
      rw [sqrt_le_iff]
      exact ⟨hp.le, by linarith [(abs_lt.mp hc).2]⟩
    cash

namespace Scene

def recipe (S : Scene) : Recipe where
  N := ⌈S.X^12⌉₊
  η := jitter S.X
  pos := by
    cash [one_le_pow₀ (n:=12) S.big] over ℝ
  jitter := jitter_pos _
  small := by cash [S.big,jitter_high S.X,add_one_le_exp (100*S.X)]
  integer := ⟨_,rfl⟩

end Scene

private def threshold (G : Gear r) (K : ℝ) := max 2 (10^20 * (K+G.charge+G.g))

theorem Budgets.deliver (b : Budgets A θ r) (hr : 0 < r)
    (rt : ℕ) (ht : (rt : ℝ) ≤ r) : CellTests A θ rt := by
  intro c hc
  have hr' : max c 0 < r := max_lt (hc.trans_le ht) hr
  obtain ⟨g,hg⟩ := Gear.choose hr hr'
  obtain ⟨T,k,hk',hb⟩ := b g
  refine ⟨max c 0,le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (threshold g k)] with X h
  obtain ⟨hx₂,hx⟩ := max_le_iff.mp h
  have hx₁ : 1 ≤ X := by cash
  let S : Scene := ⟨X,hx₁⟩
  have hn : (S.recipe.N : ℝ) ≤ X^13 := by
    change (⌈X^12⌉₊ : ℝ) ≤ _
    cash [one_le_pow₀ (n:=12) hx₁]
  have hs : Scenario g k S S.recipe (X^90) (X^24) (max c 0) := by
    refine ⟨⟨rfl,hn,Nat.le_ceil _⟩,le_rfl,?_,le_max_right _ _,hg.le,hx⟩
    change (S.recipe.N : ℝ) * X^10 ≤ _
    exact (mul_le_mul_of_nonneg_right hn (by cash)).trans
      (by rw [←pow_add]; exact pow_le_pow_right₀ hx₁ (by decide))
  exact hs.deliver hr hk' hb

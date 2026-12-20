/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Sum

/-!
# Price comparisons and laws

A comparison of two generators holds in every context. The volume
estimates only use the point mass at the price of the fare.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {S X I R K : Type}

namespace Gen

/-- Confined to temperatures in s (and zero). -/
def In (g : Gen K R) (s : Finset Plane) : Prop :=
  g.supp ⊆ insert 0 (s : Set Plane)

/-- Modify coefficients. -/
def set (g : Gen K R) (T : Matrix R g.X K) : Gen K R := { g with T }

/-- Replace scores. -/
def rescore (g : Gen K R) (s : g.X → ℝ) (hs : g.view.Score s) : Gen K R :=
  { g with s, hs }

/-- Column bijection preserving legs, scores and coefficients. -/
structure Iso (g h : Gen K R) (e : g.X ≃ h.X) : Prop where
  rel : ∀ a x y, g.view.rel a x y ↔ h.view.rel a (e x) (e y)
  s : ∀ x, g.s x = h.s (e x)
  tensor : ∀ i x, g.T i x = h.T i (e x)

/-- Produce a generator from a sparse view on abstract legs and their positions/scores.
Useful for placement interpolation. -/
def placed [Finite X] {V : View S X} (hV : V.Separates) (T : Matrix R X K) (f : S → Plane)
    (s : X → ℝ) (hs : (V.map f).Score s) : Gen K R where
  X := X
  view := V.map f
  sep := fun _ _ h => hV (fun a => h (f a) _ rfl)
  s := s
  hs := hs
  T := T

/-- Adjoin an isolated class. -/
def opRel (R : X → X → Prop) : Option X → Option X → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False

/-- Optional active tag. -/
def opt (s : Finset Plane) (V : View Plane X) : View Plane (Option X) where
  rel a x y := a ∈ insert 0 s → opRel (V.rel a) x y
  equivalence a := {
    refl := by
      rintro (_ | x) _
      · trivial
      · exact V.refl a x
    symm := by
      rintro (_ | x) (_ | y) h ha
      all_goals specialize h ha
      all_goals first | exact h | exact V.symm h
    trans := by
      rintro (_ | x) (_ | y) (_ | z) h k ha
      all_goals specialize h ha; specialize k ha
      all_goals first | exact False.elim h | exact False.elim k | trivial | exact V.trans h k }
  fin := (insert 0 s).finite_toSet.subset (by
    rintro _ ⟨_, _, h⟩
    exact (Classical.not_imp.mp h).1)

variable [Field K]

/-- Test in auxiliary context (scores u, legs V; inactive background B;
active input A paired with generator on rows; active-branch score offset c). -/
def test {C : Tariff K} [Finite R] [Finite X]
    (P : Price Site C) (r : ℝ) (s : Finset Plane)
    (V : View Site X) (u : X → ℝ) (A : Matrix X R K) (B : X → K)
    (g : Gen K R) (c : ℝ) : WithBot ℝ :=
  P.score (V.prod ((opt s g.view).map (cloud r)))
    (fun i => u i.1 + i.2.elim 0 (fun x => g.s x + c))
    (fun i => i.2.elim (B i.1) (fun x => ∑ᶠ j, A i.1 j * g.T j x))

/-- Context-monotone generator comparison: replacing h by g shifted back
by the cost c, optionally inside active branch, never increases scored price.
Both generators are confined to the indicated temperatures (zero always implicit)
and an active/inactive tag may be required at these temperatures. -/
structure Gets (C : Tariff K) (r : ℝ) (s : Finset Plane) (c : ℝ) [Finite R]
    (g h : Gen K R) : Prop where
  outIn : g.In s
  inIn : h.In s
  bound (P : Price Site C) {X : Type} [Finite X] {V : View Site X} {u : X → ℝ}
    (hV : V.Separates) (hu : V.Score u) (A B) {t} (ht : s ⊆ t) (a : ℝ) :
    test P r t V u A B g (a - c) ≤ test P r t V u A B h a

end Gen

variable [Field K]

/-- Unit loss multiplier. -/
def tariffUnit (r t : ℝ) (s : Finset Plane) : ℝ :=
  |r| * width (insert 0 s) + (s.card + 2 : ℝ) * t

/-- Unit loss at this tariff (typically multiply by log tag count). -/
def Tariff.unit (C : Tariff K) (r : ℝ) (s : Finset Plane) : ℝ :=
  tariffUnit r C.c s

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {C : Tariff K}

namespace Price

/-- Scored quote, in ℝ. -/
def scoreReal [Finite X] (P : Price E C) (V : View E X) (s : X → ℝ) (T : X → K) : ℝ :=
  (P.score V s T).unbotD 0

/-- Hub quote, in ℝ. -/
def hubReal [Finite R] (P : Price Site C) (r : ℝ) (g : Gen K R) (J : ℝ) : ℝ :=
  (P.hubPrice r g J).unbotD 0

end Price

/-- A price viewed as a point mass. -/
structure Law (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] (C : Tariff K) where
  dirac ::
  price : Price E C

namespace Law

def score [Finite X] (L : Law E C) (V : View E X) (s : X → ℝ) (T : X → K) : ℝ :=
  L.price.scoreReal V s T

def hubReal [Finite R] (L : Law Site C) (r : ℝ) (g : Gen K R) (J : ℝ) : ℝ :=
  L.price.hubReal r g J

def vol [Finite R] (L : Law Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  L.price.vol r g

def total [Finite R] (L : Law Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  Nat.card R * L.vol r g

/-- Translation invariance for scores. -/
structure Good (L : Law Site C) : Prop where
  transl {X : Type} [Finite X] {V : View Site X} {s : X → ℝ}
      (hV : V.Separates) (hs : V.Score s) (T : X → K) (e : Site) :
    L.score (V.map (· + e)) s T = L.score V s T

end Law

end OAI.NumberTheory.HeckeWeil.T

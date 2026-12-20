/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Palette
public import OAI.NumberTheory.RankCircuits.Window.Thin.Spacing
public import OAI.NumberTheory.RankCircuits.Window.Rail.Basic
public import OAI.NumberTheory.RankCircuits.Window.Heat.Clip

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real


/-- Rails at primes in S. -/
structure Tracks (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) where
  rail : ∀ p ∈ S, Rail (logp p) (θ p)

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

open Classical in
def Tracks.strip (R : Tracks S θ) (p : Nat.Primes) (s : Set ℝ) : Measure RailPoint :=
  if h : p ∈ S then (R.rail p h).strip s else 0

def band := Set.Ioc 0 width

/-- Cell crossing interval for cells with end-grid coordinates x,y (lower ends),
translated by t. -/
def stripe (x y : ℝ) (q : PPIdx) (t : ℝ) :=
  Set.Ioc (t + max x (y-shift q)) (t + min x (y-shift q) + width)

def bank (X : ℝ) : ℝ := 10^5 * X^4
def jitter (X : ℝ) : ℝ := (2 * ⌈exp (100*X)⌉₊ : ℝ)⁻¹
def jitWeight (X : ℝ) := jitter X ^ 2 / 3

abbrev Two := Style × Style

namespace Palette

variable (X : ℝ)

/-- Bank with style variation. -/
def b (a : Style) := bank X * z a

/-- Scalar profile. -/
def fb (a : Style) := f a * b X a

def ff (a : Two) := f a.1 * f a.2

/-- Crossing payoff on two styles and velocities. The parameter h is the product of the marks. -/
def payoff (h : ℝ) (a : Two) (u v : ℝ) :=
  ff a * (b X a.1 * b X a.2 +
    h * (clip (C X a.1) u * clip (C X a.2) v) +
    jitWeight X * (clip (C X a.1 / jitter X) u * clip (C X a.2 / jitter X) v))

/-- Moment for the scalar correction. -/
def moment (a : Style) (g : ℝ → ℝ) :=
  ∫ z in band, fb X (atStyle z a) * g z

def charge (d : ℝ) (a : Two) :=
  exp (d/2) *
    (moment X a.1 (fun z => exp (-z/2)) * moment X a.2 (fun z => exp (z/2))) +
  exp (-d/2) *
    (moment X a.1 (fun z => exp (z/2)) * moment X a.2 (fun z => exp (-z/2)))

variable (R : Tracks S θ)

/-- Reward at one prime-power. -/
def reward (q : PPIdx) (x y i t : ℝ) (a : Two) :=
  ∫ z, payoff X i
    (atStyle (z.1 - (t+x)) a.1, atStyle (z.1 + shift q - (t+y)) a.2)
    z.2.1 (rot (ppAngle θ q) z.2).1
    ∂R.strip q.1 (stripe x y q t)

/-- Cell score for x<y at translation t with mark product i. -/
def cellScore (x y i t : ℝ) (a : Two) :=
  (∑ q ∈ patch S (y-x), weight q * reward X R q x y i t a) -
    charge X (y-x) a

/-- Score with echoes but omitting echo-echo. -/
def echoScore (ζ g x y i t : ℝ) (a : Two) :=
  cellScore X R x y i t a + exp (-g / 2) * (
    cellScore X R (x-g) y (ζ*i) t a +
    cellScore X R (y-g) x (ζ*i) t a.swap)

def sortedScore (ζ g x y i t : ℝ) (a : Two) :=
  if x < y then echoScore X R ζ g x y i t a
  else echoScore X R ζ g y x i t a.swap

end Palette

variable (S θ)

/-- Layout inequality for a gap. -/
def LayoutBound (X U D c g : ℝ) : Prop :=
  ∃ R : Tracks S θ,
    ∀ (n : ℕ) (x : Fin (n+1) → ℝ), (∀ i, x i ∈ Set.Icc 0 U) → Separated x →
      ∀ (t : ℝ) (a : Fin (n+1) → Style),
        (∑ p ∈ (Finset.univ : Finset (Fin (n+1))).offDiag,
          (Palette.sortedScore X R 1 g (x p.1) (x p.2) 1 t (a p.1, a p.2) +
            (width^2 * c - X⁻¹/4))) ≤ D * (n+1)

/-- Inequality for all sufficiently large and accurate echoes of positive sign. -/
def CellBound (X U D c : ℝ) : Prop :=
  ∃ T : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |cos (2 * k * θ p) - -1| < δ →
      LayoutBound S θ X U D c (2 * k * logp p)

/-- Wide-span rank tests. -/
def CellTests (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∃ c' ≥ c,
    ∀ᶠ X in atTop, CellBound S θ X (X^90) (X^24) c'

end OAI.NumberTheory.RankCircuits.Window

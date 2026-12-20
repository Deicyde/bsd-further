/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.System

/-!
# API: volume rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter Topology

namespace Law

/-- Rules for volumes in laws (averages), including cold row operations, product,
comparison, splitting, convexity. Apply also to a single price using point mass. -/
class VolRules : Prop where
  vol_limit {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full) :
    Tendsto (fun J => L.hubReal r g J - (J + C.c) * Real.log (Nat.card R))
      atTop (𝓝 (L.vol r g))
  vol_le_hub {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full) (J : ℝ) :
    L.vol r g ≤ L.hubReal r g J - (J + C.c) * Real.log (Nat.card R)
  vol_subsingleton {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      [Subsingleton R] (L : Law Site C) (r : ℝ) (g : Gen K R) (i : R) :
    L.vol r g = L.score (g.view.map (cloud r)) g.s (g.T i)
  vol_wire {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) (a : Plane) :
    L.vol r (Gen.wire K R a) = 0
  vol_iso {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g h : Gen K R} {e} (he : Gen.Iso g h e) :
    L.vol r g = L.vol r h
  vol_rows {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {D : Type} [Finite D] (g : Gen K R) (e : D ≃ R) :
    L.vol r (g.rows e) = L.vol r g
  vol_left {K : Type} [Field K] {R : Type} [Finite R]
      (L : Law Site (Tariff.cold K)) (r : ℝ) [Fintype R] [DecidableEq R]
      (g : Gen K R) {A : Matrix R R K} (h : A.det ≠ 0) :
    L.vol r (g.left A) = L.vol r g

  vol_shift {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      [Nonempty R] (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full) (c : ℝ) :
    L.vol r (g.shift c) = L.vol r g + c
  vol_prod {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      [Nonempty R] (L : Law Site C) (r : ℝ)
      {D : Type} [Finite D] [Nonempty D] {g : Gen K R} {h : Gen K D}
      (hg : g.Full) (hh : h.Full) :
    L.vol r (g.prod h) = L.vol r g + L.vol r h
  vol_face {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full)
      {U : Matrix R g.X K} (hu : (g.set U).Full) (a : R → ℝ) {b} (hb : g.view.Score b)
      (nn : ∀ i x, g.T i x ≠ 0 → a i ≤ b x)
      (face : ∀ i x, U i x = if a i = b x then g.T i x else 0) :
    L.vol r (g.set U) ≤ L.vol r g
  vol_gets {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      [Nonempty R] (L : Law Site C)
      {g h : Gen K R} {r s c} (p : Gen.Gets C r s c g h) (hg : g.Full) :
    L.vol r g ≤ L.vol r h + c
  vol_transl {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (h : L.Good) (r : ℝ) {g : Gen K R} (hg : g.Full) (e : Plane) :
    L.vol r (g.move (· + e)) = L.vol r g
  vol_convex {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full)
      {s t u} (hs : g.view.Score s) (ht : g.view.Score t) (hu : g.view.Score u)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (he : u = a • s + b • t) :
    L.vol r (g.rescore u hu) ≤ a * L.vol r (g.rescore s hs) + b * L.vol r (g.rescore t ht)
  vol_joint {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (h : ¬ C.arch) (r : ℝ)
      {S X : Type} [Finite X] {V : View S X} (hV : V.Separates)
      {s t u} (hs : V.Score s) (ht : V.Score t) (hu : V.Score u)
      {T : Matrix R X K} (hT : LinearIndependent K T)
      (f g : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (he : u = a • s + b • t) :
    L.vol r (Gen.placed hV T (a • f + b • g) u (hu.map _)) ≤
      a * L.vol r (Gen.placed hV T f s (hs.map _)) +
      b * L.vol r (Gen.placed hV T g t (ht.map _))

export VolRules (vol_limit vol_le_hub vol_subsingleton vol_wire vol_iso vol_rows
  vol_left vol_shift vol_prod vol_face vol_gets vol_transl vol_convex vol_joint)
end Law

/-- Volume rules and the exact entropy correction for tagged sums. -/
class VolAPI : Prop where
  rules : Law.VolRules
  total_sum {K : Type} [Field K] {C : Tariff K} [C.Full]
      (L : Law Site C) (r : ℝ)
      {I : Type} [Fintype I] {D : I → Type} [∀ i, Finite (D i)]
      {g : ∀ i, Gen K (D i)} (hg : ∀ i, (g i).Full)
      {h : Gen K (Σ i, D i)} (hh : h.Full) {x : Plane}
      (he : ∀ J, L.price.hubPrice r h J = soft (width {hub J, cloud r 0, cloud r x} + C.c)
        (fun i => L.price.hubPrice r (g i) J)) :
    L.total r h = (∑ i, L.total r (g i)) +
      |r| * width (insert 0 {x}) / 2 *
        (Nat.card (Σ i, D i) * Real.log (Nat.card (Σ i, D i)) -
         ∑ i, Nat.card (D i) * Real.log (Nat.card (D i)))

attribute [instance] VolAPI.rules

namespace Law
export VolAPI (total_sum)
end Law

/-- Nonarchimedean laws are translation invariant. -/
class StripAPI : Prop where
  good_of_nonarch {K : Type} [Field K] {C : Tariff K} (L : Law Site C)
      (h : ¬ C.arch) : L.Good

namespace Law
export StripAPI (good_of_nonarch)
end Law

end OAI.NumberTheory.HeckeWeil.T

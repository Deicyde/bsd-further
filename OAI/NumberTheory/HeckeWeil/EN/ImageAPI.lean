/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.GradeAPI
public import OAI.NumberTheory.HeckeWeil.EN.Tiny
public import OAI.NumberTheory.HeckeWeil.EN.Image

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale}

/-- Image laws for quasi-additive label maps. -/
class ImageResults (G : Geo s) {A B : Reg s} (f : Value A B) : Prop where
  -- On the state geometry, in particular for nonlinear probes.
  emit_pull [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {x : G C} {a} (hx : Lower x a)
      (g : Value C A) (y : Em G B) :
    Emit x g (pull a f y).val ↔ Emit x (f ∘ₑ g) y.val

  -- Adjoint rules
  le_push [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x : Em G A) (y : Em G B) :
    y ≤ push b f x ↔ y ≤ anchor b ∧ Emit x.val f y.val
  pull_emit [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) :
    Emit (pull a f y).val f y.val
  emit_push [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x : Em G A) :
    Emit x.val f (push b f x).val

  -- Interactions with anchors and translations
  pull_lower [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) :
    anchor a ≤ pull a f y
  push_upper [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x : Em G A) :
    push b f x ≤ anchor b
  pull_upper [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b)
      {y : Em G B} (hy : y ≤ anchor b) :
    pull a f y ≤ anchor b
  pull_cap [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b)
      {y : Em G B} (hy : InCap a b y) :
    InCap a b (pull a f y)
  push_cap [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b)
      {x : Em G A} (hx : InCap a b x) :
    InCap a b (push b f x)
  pull_anchor [EmAPI] [ProjLaw G] (hf : Quasi f) (a) :
    pull a f (anchor a : Em G B) = anchor a
  push_anchor [EmAPI] [ProjLaw G] (hf : Quasi f) (b) :
    push b f (anchor b : Em G A) = anchor b
  pull_raise [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b) (y : Em G B) :
    pull a f y ⊔ anchor b = pull b f y
  push_lowering [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b) (x : Em G A) :
    push b f x ⊓ anchor a = push a f x
  pull_shift [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) (t) :
    pull a f (shift y t) = shift (pull (a - t) f y) t

  -- Functoriality
  pull_mono [EmAPI] [ProjLaw G] (hf : Quasi f) (a) :
    Monotone (pull (G := G) a f)
  pull_sup [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y z : Em G B) :
    pull a f (y ⊔ z) = pull a f y ⊔ pull a f z
  push_inf [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x z : Em G A) :
    push b f (x ⊓ z) = push b f x ⊓ push b f z
  pull_comp [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {g : Value C A} (hg : Quasi g)
      (a) (y : Em G B) :
    pull a (f ∘ₑ g) y = pull a g (pull a f y)
  pull_pair [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {g : Value A C} (hg : Quasi g)
      (a) (y : Em G B) (z : Em G C) :
    pull a (f.pair g) (y ⊞ₑ z) = pull a f y ⊔ pull a g z

  -- Additive structure; tiny values
  pull_neg [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) :
    pull a (-f) y = pull a f y
  pull_add [EmAPI] [ProjLaw G] (hf : Quasi f) {g : Value A B} (hg : Quasi g)
      (a) (y : Em G B) :
    pull a (f + g) y ≤ pull a f y ⊔ pull a g y
  pull_tiny [EmAPI] [ProjLaw G] (hf : Quasi f) {g : Value A B} (h : Tiny (f - g))
      (a) (y : Em G B) :
    pull a f y = pull a g y

  -- Length and metric
  gap_pull_push [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
      (hx : anchor a ≤ x) (hy : y ≤ anchor b) :
    gap (pull a f y) x = gap y (push b f x)
  gap_pull [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y z : Em G B) :
    gap (pull a f y) (pull a f z) ≤ gap y z
  len_pull_zero [EmAPI] [ProjLaw G] (hf : Quasi f) {y : Em G B} (hy : 0 ≤ y) :
    len (pull 0 f y) ≤ len y

  -- Twist, universal properties
  val_twist [EmAPI] [ProjLaw G] (hf : Quasi f) (x : Em G A) (y : Em G B) :
    (twist f x y).val = (Gate.difference f).act (x.val ⊗ₑ y.val)
  twist_cap [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
      (hx : InCap a b x) (hy : InCap a b y) :
    InCap a b (twist f x y)
  ker_twist [EmAPI] [ProjLaw G] (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    (twist f x y).ker = x ⊔ pull a f y
  port_twist [EmAPI] [ProjLaw G] (hf : Quasi f) (x : Em G A) {b} {y : Em G B} (hy : y ≤ anchor b) :
    (twist f x y).port = y ⊓ push b f x
  sup_twist [EmAPI] [ProjLaw G] (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x)
      (y : Em G B) :
    twist f x y ⊔ (y ⊞ₑ x) = y ⊞ₑ (x ⊔ pull a f y)

namespace Quasi
export ImageResults (
  emit_pull le_push pull_emit emit_push pull_lower push_upper pull_upper pull_cap push_cap
  pull_anchor push_anchor pull_raise push_lowering pull_shift pull_mono pull_sup push_inf
  pull_comp pull_pair pull_neg pull_add pull_tiny gap_pull_push gap_pull len_pull_zero
  val_twist twist_cap ker_twist port_twist sup_twist)
end Quasi

/-- Further image laws (e.g. for tiny maps). -/
class ImageMiscResults (G : Geo s) : Prop where
  pull_id [EmAPI] [ProjLaw G] {A} (a) (y : Em G A) :
    pull a (Value.id _) y = y ⊔ anchor a
  pull_zero [EmAPI] [ProjLaw G] {A B} (a) (y : Em G B) :
    pull a (0 : Value A B) y = anchor a

export ImageMiscResults (pull_id pull_zero)

attribute [simp] ImageMiscResults.pull_id ImageMiscResults.pull_zero

/-- Pull, push, probe API. Extends GradeAPI. -/
class ImageAPI : Prop extends GradeAPI where
  image : ∀ {s : Scale} (G : Geo s) {A B : Reg s} (f : Value A B) [ProjLaw G] [EA G],
      ImageResults G f
  imageMisc : ∀ {s : Scale} (G : Geo s) [ProjLaw G] [EA G], ImageMiscResults G

attribute [instance] ImageAPI.image ImageAPI.imageMisc

end OAI.NumberTheory.HeckeWeil.Ent

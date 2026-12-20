/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Frames
public import OAI.NumberTheory.EllipticRank.Rebase.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square

/-! ## Coarsening -/

structure Scope (p : Params) where
  L : Scale
  le : L ≤ p.G
  bigger : p.h < L

abbrev Scope.drop {p} (r : Scope p) : Params :=
  { p with
    G := r.L
    sharp_ge := le_trans r.le p.sharp_ge
    gaps := by
      rcases p.gaps with ⟨a,b,c,d,e,_⟩
      exact ⟨a,b,c,d,e,r.bigger⟩
    fits := ⟨p.fits.log_dg,p.fits.rd,p.fits.kit,p.fits.ram⟩ }

/-- Plates builder. -/
structure KitParts (p : Params) where
  engine : Motor p
  paper : Liner true ⟨p, engine⟩
  ink : Printing ⟨⟨p,engine⟩,paper⟩

abbrev KitParts.out {p} (b : KitParts p) : Plates true :=
  ⟨⟨⟨p,b.engine⟩,b.paper⟩,b.ink⟩

/-- Relating all the objects and maps of two stations by portals. -/
structure Render (z : Plates false) (r : Scope z.toParams) (b : KitParts r.drop) where
  tune : Tune z.G r.L
  unit : tune.unit = z.unit
  one : b.out.unit = 1
  V (x) : Portal tune (z.V x) (b.out.V x)
  V₂ (x p) : Portal tune (z.V₂ x p) (b.out.V₂ x p)
  Vy (x p) : Portal tune (z.Vy x p) (b.out.Vy x p)
  Y₂ (s p) : Portal tune (z.Y₂ s p) (b.out.Y₂ s p)
  Y (s p m) : Portal tune (z.Y s p m) (b.out.Y s p m)
  Lens (s t p) : Portal tune (z.Lens s t p) (b.out.Lens s t p)
  tray (s p q m) : (Y₂ s p).Matches (z.tray s p q m) (b.out.tray s p q m)
  film (x p) : (V₂ x p).Matches (z.film x p) (b.out.film x p)
  cost (s p m) : tune.Span (z.cost s p m) (b.out.cost s p m)
  permit : z.permit = b.out.permit
  vx (x y A) : (V x).Maps (V y) (z.vx x y A) (b.out.vx x y A)
  vy (p x y A) : (Vy x p).Maps (Vy y p) (z.vy p x y A) (b.out.vy p x y A)
  vy₂ (p x y A) : (V₂ x p).Maps (V₂ y p) (z.vy₂ p x y A) (b.out.vy₂ p x y A)
  ev (s x) : (V x).Maps (V s.mu) (z.ev s x) (b.out.ev s x)
  br (s A) : (V s.mu).Maps (V s.mu) (z.br s A) (b.out.br s A)
  res (s t) : (V s.mu).Maps (V t.mu) (z.res s t) (b.out.res s t)
  rad (s a) : (V s.mu).Maps (V s.mu) (z.rad s a) (b.out.rad s a)
  ey (s p x) : (Vy x p).Maps (Y s p .canon) (z.ey s p x) (b.out.ey s p x)
  resY (s t p m) : (Y s p m).Maps (Y t p m) (z.resY s t p m) (b.out.resY s t p m)
  radY (s p m a) : (Y s p m).Maps (Y s p m) (z.radY s p m a) (b.out.radY s p m a)
  fly (s p m n A) : (Y s p m).Maps (Y s p n) (z.fly s p m n A) (b.out.fly s p m n A)
  ey₂ (s p x) : (V₂ x p).Maps (Y₂ s p) (z.ey₂ s p x) (b.out.ey₂ s p x)
  ver₂ (s p A) : (Y₂ s p).Maps (Y₂ s p) (z.ver₂ s p A) (b.out.ver₂ s p A)
  res₂ (s t p) : (Y₂ s p).Maps (Y₂ t p) (z.res₂ s t p) (b.out.res₂ s t p)
  pour (s p q m) : ((tray s p q m).obj).Maps (Y s p m) (z.pour s p q m) (b.out.pour s p q m)
  lo (s t p) : (Y s p .canon).Maps (Lens s t p) (z.lo s t p) (b.out.lo s t p)
  hi (s t p) : (Y t p .canon).Maps (Lens s t p) (z.hi s t p) (b.out.hi s t p)
  focus (s t s' t' p) : (Lens s t p).Maps (Lens s' t' p) (z.focus s t s' t' p) (b.out.focus s t s' t' p)
  beam (s t p A B) : (Lens s t p).Maps (Lens s t p) (z.beam s t p A B) (b.out.beam s t p A B)
  cut (p x y) : (Vy x p).Maps (Vy y p) (z.cut p x y) (b.out.cut p x y)
  arc (p x a b') : (Vy x p).Maps (Vy x p) (z.arc p x a b') (b.out.arc p x a b')
  slice (x p) : ((film x p).obj).Maps (Vy x p) (z.slice x p) (b.out.slice x p)

  double (x p) {U u} : (V x).Matches U u →
    (V₂ x p).Matches (z.onDouble p U) (b.out.onDouble p u)

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Rebase.Ember
public import OAI.NumberTheory.EllipticRank.Rebase.Spout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem raise {m n a} (hm : b.paper.Valid m) (hn : b.paper.Valid n)
    (h : z.Flies s p m n a) :
    ∃ e : ℕˢ, b.paper.Seat e ∧ z.Sky s p (z.vertical p (z.powMat p e) * a) :=
  ⟨_,b.paper.seat_liftBill hs hp hm hn,z.climb hs hp h⟩

theorem sends_air {a} (k : z.Sky s p a) :
    ∃ f, Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p a) f :=
  ⟨_,etch_spec (P := True)
    (h := fun _ => Preserves.between (b.fy₂ hs hp) (b.fy₂ hs hp) (k.keeps b.syncL) (k.keeps b.syncU))
    trivial⟩

theorem pour_air {a f} (k : z.Sky s p a)
    (i : Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p a) f)
    {q m n} (hq : b.paper.Seat q) (hm : b.paper.Valid m) (hn : b.paper.Valid n)
    (g : z.Flies s p m n a) :
    Mounts f (b.paper.fly s p m n a) (b.paper.pour s p q m) (b.paper.pour s p q n) :=
  (b.port hs hp hq hm).mount (b.port hs hp hq hn)
    i (b.sends_fly hs hp hm hn g)
    (z.breeze.pour_fly hs hp (b.seat hq) (b.valid hm) (b.valid hn) k.flies g)

end Span

end OAI.NumberTheory.RankCircuits.Square

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
open Classical
variable {s t : Slot} {a b : Mode}

@[internal] def rewind (p : HPrime) (q : ℕˢ) (a : Mode) :=
  if p = z.q then a.twist q else a

lemma light_rewind {q} (hq : z.Seat q) (ha : z.Light a) : z.Light (z.rewind p q a) := by
  unfold rewind; split
  · unfold Light; rw [Mode.shift_twist, load_add]; trop
  · exact ha

lemma valid_unwind' {q} (hq : z.Seat q) (ha : z.Valid a) : z.Valid (z.unwind p q a) := by
  unfold unwind; split
  · exact ha.twist (by unfold load; rw [show ((-(q : ℤˢ) : ℤˢ) : ℝˢ) =
      - ((q : ℤˢ) : ℝˢ) by standardize; simp]; trop)
  · exact ha

lemma rewind_unwind (p q a) : z.rewind p q (z.unwind p q a) = a := by
  unfold rewind unwind; split
  · rw [← Mode.twist_add,neg_add_cancel,Mode.twist_zero]
  · rfl

@[internal] def winch (q : ℕˢ) : z.Wind p := z.jib z.q q

lemma winch_berth (s a q) :
    z.winch (p := p) q ◃ z.berth s a = z.berth s (z.rewind p q a) := by
  unfold winch rewind; split
  · subst p; rw [jib_p,berth_twist]
  · exact z.jib_off_berth (Ne.symm ‹_›) s a _

lemma winch_bowtop (s a q) :
    z.winch (p := p) q ◃ z.bowtop s a = z.bowtop s (z.rewind p q a) := by
  rw [bowtop,Wind.swap,winch_berth]

lemma winch_stern (s a q) :
    z.winch (p := p) q ◃ z.stern s a = z.stern s (z.rewind p q a) := by
  rw [stern,Wind.swap,winch_berth]

/-- Safety criterion for mounting via tray. -/
structure Hoist (s : Slot) (p : HPrime) (q : ℕˢ) (a : Mode) : Prop where
  deep : z.baseboard s ≤ z.winch (p := p) q ◃ z.stern s a
  roll : z.stroke 4 ◃ z.plain s ≤ z.winch (p := p) q ◃ z.bowtop s a
  safe : z.winch (p := p) q ◃ z.bowtop s a ≤ z.plain s

lemma Hoist.base {z : Boat} {q} (h : z.Hoist s p q a) :
    z.baseboard s ≤ z.winch (p := p) q ◃ z.bowtop s a :=
  h.deep.trans (Wind.mono _ (z.stroke_anti (by norm_num) _))
variable (hp : z.Has p) (hs : z.Live s)
variable {q : ℕˢ} (hq : z.Seat q)

include hp hs hq
lemma stirs (ha : z.Light a) : z.Hoist s p q a := by
  have h : z.Light (z.rewind p q a) := z.light_rewind hq ha
  constructor
  · rw [winch_stern]
    exact z.stroke_inward hp hs (by trop) h (by norm_num)
  · rw [winch_bowtop]
    exact z.stroke_inward hp hs (by trop) h (by norm_num)
  · rw [winch_bowtop]
    exact z.stroke_le hp hs h (by trop) (by norm_num)

end Boat
end OAI.NumberTheory.RankCircuits.Square

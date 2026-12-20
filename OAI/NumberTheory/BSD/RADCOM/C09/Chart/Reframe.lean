/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack

/-!
# Changing a frame on the same carrier

Identity isometry need not imply equality of frames, but we
can substitute in most facts about frames.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.Chart

open Sheet

variable {G : Sheet} {S : Shell G} {c : Chart S ℝ}
variable {A B D A' B' : S.F} {X Y : G.Ob} {f : G.Arr}

theorem Isom.src_eq (h : c.Isom A B X.id) : S.η A = X :=
  h.on.src.symm

theorem Integral.reframe_src (h : c.Integral A B f) (hc : c.Law) (i : c.Isom A A' X.id) :
    c.Integral A' B f := by
  simpa [h.on.src, i.src_eq] using h.comp hc (i.symm hc).toIntegral

theorem Integral.reframe_tgt (h : c.Integral A B f) (hc : c.Law) (i : c.Isom B B' Y.id) :
    c.Integral A B' f := by
  simpa [h.on.tgt, i.src_eq] using i.toIntegral.comp hc h

theorem Tight.reframe_src (h : c.Tight A B f) (hc : c.Law) (i : c.Isom A A' X.id) :
    c.Tight A' B f := by
  refine ⟨h.toIntegral.reframe_src hc i, ?_⟩
  have : c.deg A f.ker = c.deg A' f.ker := (i.same hc).eq (h.toRational.ker hc)
  rw [← this, h.deg_ker_im, i.d_eq hc]

theorem Tight.reframe_tgt (h : c.Tight A B f) (hc : c.Law) (i : c.Isom B B' Y.id) :
    c.Tight A B' f := by
  refine ⟨h.toIntegral.reframe_tgt hc i, ?_⟩
  have : c.deg B f.im = c.deg B' f.im := (i.same hc).eq (h.toRational.im hc)
  rw [← this, h.deg_ker_im]

variable {ι : Type*} [Finite ι] {s : G.Stack ι} {a b : ι → S.F}

end OAI.NumberTheory.BSD.RADCOM.Chart

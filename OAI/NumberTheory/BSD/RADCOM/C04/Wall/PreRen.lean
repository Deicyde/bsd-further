/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ren
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MarkBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Regular
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic

/-!
# Renaming axis indices
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {J : Type} {C : Sheet}
  {W : WallRep C J} {D D' : WallDom}
  {A : HMat ℕ} {p : Wall J}

variable {r : ℕ → ℕ} {s t : Finset ℕ} {rw : Bool}

namespace WallDom

/-- The domain `D'` includes `D` renamed along `r`. -/
structure Ren (D D' : WallDom) (r : ℕ → ℕ) : Prop where
  valid {A : HMat ℕ} : D.Valid A → D'.Valid (A.ren r)
  ray {v} : D.Ray v → D'.Ray (v.renR r)
  scalar {a} : D.Scalar a → D'.Scalar a

theorem Ren.step (h : D.Ren D' r) (hp : D.Step p) : D'.Step (p.ren r) :=
  ⟨h.ray hp.ray, h.scalar hp.scalar, hp.nonneg⟩

theorem Valid.ren (h : (axes s rw).Valid A) (hr : Set.MapsTo r s t) :
    (axes t rw).Valid (A.ren r) :=
  ⟨(h.on.ren r).mono (Finset.image_subset_iff.mpr hr), h.entries.ren r⟩

theorem Ray.ren {v} (h : (axes s rw).Ray v) (hr : Set.MapsTo r s t) (hi : Set.InjOn r s) :
    (axes t rw).Ray (v.renR r) :=
  ⟨(h.cols.renR r).mono (Finset.image_subset_iff.mpr hr), h.entries.renR r,
    mt (h.cols.renR_eq_zero hi).mp h.ne⟩

theorem axes_ren (rw : Bool) (hr : Set.MapsTo r s t) (hi : Set.InjOn r s) :
    (axes s rw).Ren (axes t rw) r :=
  ⟨fun h => h.ren hr, fun h => h.ren hr hi, id⟩

end WallDom

namespace WallRep

theorem Typed.preRen (h : W.Typed D') (s : D.Ren D' r) : (W.preRen r).Typed D where
  on hA hp := by
    simpa only [preRen_X, preRen_d, HMat.ren_add, Wall.wt_ren] using h.on (s.valid hA) (s.step hp)

theorem Laws.preRen (h : W.Laws D') (s : D.Ren D' r) : (W.preRen r).Laws D where
  on := (h.typed.preRen s).on
  zero hA hp e := h.zero (s.valid hA) (s.step hp) e
  add hA hp hq ha := by
    simpa only [preRen_d, Wall.ren_add, HMat.ren_add, Wall.wt_ren] using
      h.add (s.valid hA) (s.step hp) (s.step hq) (ha.ren r)
  comm hA hp hq := by
    simpa only [preRen_d, HMat.ren_add, Wall.wt_ren] using h.comm (s.valid hA) (s.step hp) (s.step hq)

theorem Cover.preRen (h : W.Cover D') (s : D.Ren D' r) : (W.preRen r).Cover D := by
  intro A p q hA hp hq ha nz
  simpa only [preRen_d, preRen_X, HMat.ren_add, Wall.wt_ren] using h (s.valid hA) (s.step hp) (s.step hq) (ha.ren r) nz

end WallRep
end OAI.NumberTheory.BSD.RADCOM

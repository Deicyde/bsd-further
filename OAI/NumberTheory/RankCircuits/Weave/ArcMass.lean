/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.TrailMass
public import OAI.NumberTheory.RankCircuits.Weave.Arcs
public import OAI.NumberTheory.RankCircuits.Weave.Closures
public import OAI.NumberTheory.RankCircuits.Weave.Widen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth


namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
section
variable {s t u : Slot}

theorem arcFlags_self (hs : z.Live s) (X) : z.arcFlags s s X = X := by
  ext1
  rw [z.cut_arcFlags hs le_rfl, z.res_self hs]
  ext; simp [Hom.mem_image]

theorem arcFlags_arcFlags (hs : z.Live s) (ht : t ≤ s) (hu : u ≤ t) (X) :
    z.arcFlags t u (z.arcFlags s t X) = z.arcFlags s u X := by
  ext1
  rw [z.cut_arcFlags (hs.mono ht) hu, z.cut_arcFlags hs ht,
      z.cut_arcFlags hs (hu.trans ht), ←Hom.image_comp, z.res_comp hs ht hu]

variable (hs : z.Live s) (ht : t ≤ s)
include hs ht

theorem leak_arcFlags_eq {V : z.C.Obj} (f : z.X t ⟶ₕ V) (X Y) :
    (z.arcFlags s t X).leak f Y = X.leak (f.comp (z.res s t)) Y := by
  layer i
  rw [z.cut_arcFlags hs ht, Hom.image_comp]

theorem leak_arcFlags_le {f : z.X s ⟶ₕ z.X s} {g : z.X t ⟶ₕ z.X t}
    (e : (z.res s t).comp f = g.comp (z.res s t)) (X Y) :
    (z.arcFlags s t X).leak g (z.arcFlags s t Y) ≤ X.leak f Y := by
  rw [z.leak_arcFlags_eq hs ht, ←e]
  layer i
  rw [z.cut_arcFlags hs ht, Hom.image_comp]
  exact Hom.leak_image_le ..

variable {g : Scale} {X : (z.X s).Flag}
open Obj.Flag
attribute [local trop_trigger leak] leak_nonneg

theorem pieced_arcFlags (x : (z.rad s).Pieced g X) :
    (z.rad t).Pieced g (z.arcFlags s t X) := by
  intro i; rtrop [x i,z.leak_arcFlags_le hs ht (z.res_rad hs ht i) X X]

end

variable {s l r : Slot} {g : Scale}

theorem arcFlags_sup (hs : z.Live s) (hl : l ≤ s) (X Y) :
    z.arcFlags s l (X ⊔ Y) = z.arcFlags s l X ⊔ z.arcFlags s l Y := by
  ext1; simp [z.cut_arcFlags hs hl,Hom.image_sup]

theorem arcFlags_shift (hs : z.Live s) (hl : l ≤ s) (X a ma) :
    z.arcFlags s l (X.shift a ma) = (z.arcFlags s l X).shift a ma := by
  rw [z.arcFlags_eq hs hl,CutMap.map_shift]

theorem fits_arcFlags (hs : z.Live s) (hl : l ≤ s) {X : (z.X s).Flag} (hx : X.Fits g) :
    (z.arcFlags s l X).Fits g := by
  rw [z.arcFlags_eq hs hl]; exact hx.map _


theorem sisters_slice (hs : z.Live s) (p : s.Sisters l r) :
    (z.rad s).slice l.a l.b = z.rad s l.b ∧
      (z.rad s).slice r.a r.b = Hom.id _ - z.rad s l.b := by
  rw [p.1,(z.rad_sized hs).slice_left, RadialView.slice,p.2.2.1,(z.rad_sized hs).right,p.2.1]
  exact ⟨rfl,rfl⟩

theorem dim_image_res (hs : z.Live s) (sub : l.RadSub s) (U) :
    ((z.res s l).image U).dim = (((z.rad s).slice l.a l.b).image U).dim := by
  rw [←z.widen_res hs sub,Hom.image_comp,(z.widen_inj hs sub).dim_image]

theorem sisters_dim (hs : z.Live s) (p : s.Sisters l r) (U) :
    ((z.res s l).image U).dim + ((z.res s r).image U).dim =
      U.dim + ((z.rad s l.b).image U).leak U := by
  rw [z.dim_image_res hs p.left,z.dim_image_res hs p.right,
      (z.sisters_slice hs p).1,(z.sisters_slice hs p).2,
      ((z.rad_sized hs).proj _).leak]
  ring

theorem sisters_tr (hs : z.Live s) (p : s.Sisters l r) (X) :
    (z.arcFlags s l X).tr + (z.arcFlags s r X).tr = X.tr + X.leak (z.rad s l.b) X := by
  layer t
  rw [z.cut_arcFlags hs p.left.le,z.cut_arcFlags hs p.right.le]
  have whole := z.sisters_dim hs p ⊤
  simp [ (z.res_surj hs p.left.le).range,(z.res_surj hs p.right.le).range] at whole
  have cell := z.sisters_dim hs p (X.cut t)
  simp only [Obj.Flag.cut_zero]
  split <;> simp <;> linarith

variable {X : (z.X s).Flag} (hs : z.Live s)
include hs

theorem radMass_tr (x : (z.rad s).Pieced g X) :
    s.RadMass g (fun v => (z.arcFlags s v X).tr) where
  legal := by legal
  sisters {m l r} sub p := by
    have e := z.sisters_tr (hs.mono sub.le) p (z.arcFlags s m X)
    rw [z.arcFlags_arcFlags hs sub.le p.left.le,
        z.arcFlags_arcFlags hs sub.le p.right.le] at e
    rtrop only [e,z.pieced_arcFlags hs sub.le x l.b]

end Station
end OAI.NumberTheory.RankCircuits.Square

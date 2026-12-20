/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Affine
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Morphism
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Balanced
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Pull
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Degree
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Wide

/-!
# Exactness and the restriction category
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Table OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {P : GoodSet}

namespace RRack
variable (r : W.RRack P)

abbrev generic (i : SlotV) := W.η.comp (r.pt i)

local instance length : r.cat.Length := (generic r (.tape 1)).pullLength

local instance lp : (generic r (.tape 1)).LengthPreserving :=
  (generic r (.tape 1)).pullLength_lengthPreserving

lemma rho (X : r.cat.Ob) : (r.table X).ρ = X.rk :=
  (generic r (.tape 1)).rk_ob (Sheet.Map.Total.all X)

local instance ranked : r.cat.Ranked :=
  Ranked.ofPos fun X h => by
    rw [← rho]
    refine lt_of_le_of_ne (ρ_nonneg _) (Ne.symm fun e => ?_)
    have : X = 0 := r.table_injective (by
      rw [r.table_zero]
      exact (r.property X).ρ_eq_zero_iff.mp e)
    exact h (by simp [this])

def pack : W.RPack P where
  rack := r
  rho := r.rho

end RRack

variable [W.KD P]
  [SlotTheory] [SlotAffine]
  {F G : W.C.RF} {m : SlotV → W.C.Arr}

lemma image_balanced (f : F.IsRF P) (g : G.IsRF P) (h : F.IsHom G m) :
    W.Balanced G (fun i => (m i).im) := by
  have k := h.kernel_balanced f.toWeakRF g.toWeakRF
  have u := h.satIm_balanced f.toWeakRF g.toWeakRF
  have coim := (f.split k).2
  have sat := (g.split u).1
  let K i := (m i).ker
  let U i := W.sat (G.obj i) (W.η.cut (m i).im)
  have eq (i) : W.r ((F.obj i).quot (m i).ker) = W.r ((G.obj i).sub (U i)) := by
    rw [W.r_quot (k.le i), W.r_sub (u.le i),
      (W.sat_of_cut (h.isCut_im.le i)).2,
      W.η.cut_kerT, W.η.cut_imT, sub_eq_iff_eq_add]
    exact ((W.η.arr (m i)).len_add_ker.trans
      (by rw [W.η.src_arr, (h.on i).src]; rfl)).symm

  have rho : (F.quot K).ρ = (G.sub U).ρ := eq (.tape 1)
  suffices U = (fun i => (m i).im) by rw [← this]; exact u
  funext i
  have d : W.d ((F.quot K).obj i) = W.d ((G.sub U).obj i) := by
    by_cases hz : (G.sub U).ρ = 0
    · rw [coim.ρ_eq_zero_iff.mp (rho.trans hz), sat.ρ_eq_zero_iff.mp hz]
    have hdeg := sd_of_kd coim sat i
    rw [rho] at hdeg
    exact mul_right_cancel₀ hz hdeg
  rw [obj_quot, obj_sub, W.d_quot (k.le i), W.d_sub (u.le i)] at d
  apply W.sat_eq_of_le (h.isCut_im.le i) rfl
  change W.charge _ ≤ _
  rw [← d]
  rw [sub_le_iff_le_add]
  exact ((W.charge.arr_add_ker (m i)).trans (by rw [(h.on i).src]; rfl)).ge

public lemma regular_of_ops
    (zero : (0 : W.C.RF).IsRF P)
    (plus : ∀ ⦃F G : W.C.RF⦄, F.IsRF P → G.IsRF P → (F ⊞ G).IsRF P)
    (right : ∀ ⦃F : W.C.RF⦄ ⦃A⦄, F.IsRF P → W.Neutral A → (F.right A).IsRF P) :
    W.RRegular P where
  sd f g := sd_of_kd f g
  right := @right
  pack :=
    have wide : Table.Wide (fun F : W.C.RF => F.IsRF P) :=
      { valid := fun f => f.valid
        zero := zero
        plus := @plus
        kernel := fun f g h => (f.split (h.kernel_balanced f.toWeakRF g.toWeakRF)).1
        cokernel := fun f g h => (g.split (image_balanced f g h)).2 }
    ⟨RRack.pack wide.rack⟩

end OAI.NumberTheory.BSD.RADCOM.Coh

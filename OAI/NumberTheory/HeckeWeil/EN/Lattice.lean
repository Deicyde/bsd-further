/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Sorter

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A : Reg s}

section Installation

/-- Use the ambient metric. -/
local instance : MetricSpace (Em G A) :=
  MetricSpace.induced Em.val (fun _ _ => Em.ext) inferInstance

lemma val_isometry : Isometry (Em.val : Em G A → G A) :=
  Isometry.of_dist_eq (fun _ _ => rfl)

lemma val_range :
    Set.range (Em.val : Em G A → G A) = closure {x | IsEmitter x} :=
  Set.ext fun x => ⟨by rintro ⟨y, rfl⟩; exact y.mem, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- Transfer axial geometry to the closed convex subset. -/
local instance : Axial (Em G A) where
  zero := ⟨0, member_zero⟩
  comparison := OAI.NumberTheory.Transcendence.Schanuel.CAT.Geoconvex.of_range
    (by rw [val_range]; exact fun _ hx _ hy => member_chord hx hy) val_isometry
  complete := val_isometry.isUniformInducing.completeSpace
    (by rw [val_range]; exact isClosed_closure.isComplete)
  len x := len x.val
  shift x t := ⟨_, member_shift x.mem t⟩
  rate := rate (G A)
  rate_nonneg := rate_nonneg (X := G A)
  shift_zero x := Em.ext (shift_zero x.val)
  shift_shift x _ _ := Em.ext (shift_shift x.val _ _)
  len_zero := Axis.len_zero (X := G A)
  len_shift x _ := len_shift x.val _
  dist_sq_shift x y _ := dist_sq_shift x.val y.val _

/-- Order by reversed identity emission. -/
local instance : PartialOrder (Em G A) where
  le x y := Emit y.val (Value.id _) x.val
  le_refl x := member_self x.mem
  le_trans _ _ _ h k := Emit.trans k h
  le_antisymm _ _ h k := Em.ext (antisymm k h)

variable [ProjLaw G]

/-- Take meet from the ambient sorter. -/
local instance : Min (Em G A) :=
  ⟨fun x y => ⟨_, member_meet x.mem y.mem⟩⟩

/-- Take join from the ambient sorter. -/
local instance : Max (Em G A) :=
  ⟨fun x y => ⟨_, member_join x.mem y.mem⟩⟩

lemma meet_spec (x y z : Em G A) :
    z ≤ min x y ↔ z ≤ x ∧ z ≤ y :=
  meet_out x.mem y.mem (linear_id _) _

lemma join_spec (x y z : Em G A) :
    max x y ≤ z ↔ x ≤ z ∧ y ≤ z :=
  join_in x.mem y.mem _ _

/-- Meet and join really are lattice operations. -/
local instance : Lattice (Em G A) where
  inf := min
  sup := max
  inf_le_left x y := ((meet_spec x y _).mp le_rfl).1
  inf_le_right x y := ((meet_spec x y _).mp le_rfl).2
  le_inf _ _ _ h k := (meet_spec ..).mpr ⟨h, k⟩
  le_sup_left x y := ((join_spec x y _).mp le_rfl).1
  le_sup_right x y := ((join_spec x y _).mp le_rfl).2
  sup_le _ _ _ h k := (join_spec ..).mpr ⟨h, k⟩

/-- Compatibility of axial and lattice structures via sorting. -/
local instance : WBT (Em G A) where
  len_mono _ _ h := len_le h
  len_val x y := sorter_len x.val y.val
  shift_mono t _ _ h := Emit.shift h t
  monotone_shift x _ _ h := (member_self x.mem).shift_of_le h
  dist_sq_sort x y z w := sorter_dist x.val y.val z.val w.val

/-- Density for BT via raw emitters. -/
local instance installed : BT (Em G A) where
  tight x := by
    refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
    obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.mp x.mem ε hε
    exact ⟨⟨y, subset_closure hy⟩, hy.2, lt⟩

end Installation

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {G : Geo s} {A : Reg s} [ProjLaw G]

namespace Em

instance instBT : BT (Em G A) := ENProof.installed

@[simp] lemma dist_val (x y : Em G A) : dist x.val y.val = dist x y :=
  rfl

lemma isometry_val : Isometry (val : Em G A → G A) :=
  Isometry.of_dist_eq dist_val

@[simp] lemma val_zero : (0 : Em G A).val = 0 :=
  rfl

@[simp] lemma val_shift (x : Em G A) (t : ℝ) :
    (shift x t).val = shift x.val t :=
  rfl

@[simp] lemma val_anchor (t : ℝ) :
    (anchor t : Em G A).val = anchor t := by
  simp [anchor]

@[simp] lemma len_val (x : Em G A) : len x.val = len x :=
  rfl

@[simp] lemma size_val (x : Em G A) : size x.val = size x := by
  unfold size
  rw [← dist_val x, val_zero]

@[simp] lemma rate_eq : Axis.rate (Em G A) = A.rate :=
  G.rate_eq A

@[simp] lemma emit_iff (x y : Em G A) :
    Emit x.val (Value.id _) y.val ↔ y ≤ x :=
  Iff.rfl

@[simp] lemma lower_iff (x : Em G A) (t : ℝ) :
    Lower x.val t ↔ anchor t ≤ x := by
  rw [← emit_iff, val_anchor]; rfl

@[simp] lemma upper_iff (x : Em G A) (t : ℝ) :
    Upper x.val t ↔ x ≤ anchor t := by
  rw [← emit_iff, val_anchor]; rfl

variable [Conical G]

/-- Dilation on the emitter completion. -/
def emDil (t : ℝ) (x : Em G A) : Em G A :=
  ⟨dil t x.val, ENProof.member_dil x.mem t⟩

omit [ProjLaw G] in
private lemma dv (t : ℝ) (x : Em G A) :
    (emDil t x).val = dil t x.val := rfl

instance : BTCone (Em G A) where
  toBT := instBT
  dil := emDil
  dil_nonpos ht x := by apply isometry_val.injective; rw [dv, dil_nonpos ht, val_zero]
  dil_one x := by apply isometry_val.injective; rw [dv, dil_one]
  dil_mul ht hr x := by apply isometry_val.injective; rw [dv, dv, dv, dil_mul ht hr]
  dist_dil ht x y := by rw [← dist_val, dv, dv, dist_dil ht, dist_val]
  dist_dil_self ht hr x := by rw [← dist_val, dv, dv, dist_dil_self ht hr, size_val]
  dil_mono t x y h := (emit_iff _ _).mp (Emit.dil h t)

@[simp] lemma val_dil (x : Em G A) (t : ℝ) :
    (dil t x).val = dil t x.val := rfl

end Em

end OAI.NumberTheory.HeckeWeil.Ent

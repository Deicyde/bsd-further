/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Post
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Table

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

namespace Params
variable (z : Params) {p : HPrime}

/-- Local integrality with twists compensated. -/
@[internal] def Tax (a b : Mode) (A : z.localMat p) :=
  z.OkLocal (z.vertical p (z.powMat p (a.shift - b.shift)) * A)

lemma OK.integralMsg {z A} (h : OK z A) (p) : z.OkLocal (z.vertical p A) :=
  z.okLocal_vertical.mpr (h.integralAt p)

variable {a b d : Mode} {A B : z.localMat p}

lemma tax_zero (a b) : z.Tax (p := p) a b 0 := by zstd z; simp

lemma tax_ok (h : z.OkLocal A) (l : b.shift ≤ a.shift) : z.Tax a b A := by
  obtain ⟨e,t⟩ : ∃ e : ℕˢ, a.shift - b.shift = e := by
    standardize with l; exact ⟨_,(Int.toNat_of_nonneg (sub_nonneg.mpr l)).symm⟩
  rw [Tax,t]
  exact OkLocal.mul ((z.ok_powMat p e).integralMsg p) h

lemma tax_twist (a e) : z.Tax a (a.twist e) (z.vertical p (z.powMat p e)) := by
  rw [Tax,← vertical_mul,← z.powMat_add,Mode.shift_twist,show a.shift - (a.shift + e) + e = 0
      by standardize; omega,powMat_zero,vertical_one]
  exact OkLocal.one

variable {z}

lemma Tax.add (h : z.Tax a b A) (k : z.Tax a b B) : z.Tax a b (A+B) := by
  have dist (X : z.localMat p) : X*(A+B) = X*A + X*B := by zstd z; exact mul_add ..
  rw [Tax,dist]; exact OkLocal.add h k

lemma Tax.neg (h : z.Tax a b A) : z.Tax a b (-A) := by
  have d (X : z.localMat p) : X*(-A) = -(X*A) := by zstd z; exact mul_neg _ _
  have n (X : z.localMat p) : z.OkLocal X → z.OkLocal (-X) := by standardize; simp
  rw [Tax,d]; exact n _ h

lemma Tax.mul (h : z.Tax b d A) (k : z.Tax a b B) : z.Tax a d (A*B) := by
  rw [Tax,show a.shift - d.shift = b.shift - d.shift + (a.shift - b.shift) by
        standardize; omega,
      powMat_add, vertical_mul, table_assoc, ← table_assoc _ A _, z.powComm _ A,
      table_assoc A, ← table_assoc]
  exact OkLocal.mul h k

end Params
end OAI.NumberTheory.RankCircuits.Square

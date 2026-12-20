/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Route

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
namespace Route

variable {l m n : ℕ}
variable (r : Route l m n)

/-- Inner indices i of route (a prefix). -/
abbrev Node := {i : Fin l // ∃ k, r.y i k}

def row (i : r.Node) : Fin m := i.property.choose

theorem row_mem (i : r.Node) : r.y i (r.row i) := i.property.choose_spec

theorem row_eq (i : r.Node) (k : Fin m) : r.y i k ↔ r.row i = k := by
  constructor
  · intro h
    rcases le_total k (r.row i) with le|le
    · exact (r.ychain (r.row_mem i) h le_rfl le).2
    · exact (r.ychain h (r.row_mem i) le_rfl le).2.symm
  · rintro rfl
    apply row_mem

def Mark (i : r.Node) := ∃ j, r.x i j

variable {r}

def lane {i : r.Node} (h : r.Mark i) : Fin n := h.choose

theorem lane_mem {i : r.Node} (h : r.Mark i) : r.x i (lane h) := h.choose_spec

theorem lane_eq {i : r.Node} (h : r.Mark i) (j : Fin n) : r.x i j ↔ lane h = j := by
  constructor
  · intro hj
    rcases le_total (lane h) j with le|le
    · exact (r.xchain (lane_mem h) hj le_rfl le).2
    · exact (r.xchain hj (lane_mem h) le_rfl le).2.symm
  · rintro rfl
    apply lane_mem

def base (l : ℕ) : ℤ := 2*((l:ℤ)^2+1)

/-- Add a nonnegative column potential to twice the cost. Every displaced
row pays strictly more, and injectivity bounds the total potential. -/
private theorem priority_aux (cost : r.Node → Fin l → ℤ)
    (f : r.Node → Fin l) (inj : Function.Injective f)
    (wt : r.Node → ℕ)
    (lin : ∀ i, f i ≠ i → ∀ j, cost i j = base l ^ wt i * j.val)
    (strict : ∀ i j, f i ≠ i → f j ≠ j → i.val < j.val → wt j < wt i)
    (ne : f ≠ Subtype.val) :
    ∑ i, cost i i < ∑ i, cost i (f i) := by
  let w (j : Fin l) : ℤ := if h : ∃ k, r.y j k then base l ^ wt ⟨j,h⟩ else 0
  have W (i : r.Node) : w i = base l ^ wt i := dite_eq_left i.property
  have bp : 1 ≤ base l := by unfold base; nlinarith
  have nn j : 0 ≤ w j := by unfold w; split; exact pow_nonneg (by omega) _; exact le_rfl
  have total : (∑ i, w (f i)) ≤ ∑ i : r.Node, w i := by
    rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective
      (fun i : r.Node => w i) w _ (fun _ => rfl)]
    · exact Finset.sum_le_sum_of_injOn f inj.injOn (Finset.subset_univ _)
        (fun _ _ => le_rfl) (fun j _ _ => nn j)
    · exact fun j hj => dite_eq_right fun h => hj ⟨⟨j,h⟩,rfl⟩
  have move (i : r.Node) (hi : f i ≠ i) :
      2 * cost i i + w i < 2 * cost i (f i) + w (f i) := by
    rw [lin i hi, lin i hi, W i]
    have pos := pow_pos (show 0 < base l by omega) (wt i)
    rcases lt_or_gt_of_ne hi with h|h
    · let j : r.Node := ⟨f i, r.closed (r.row_mem i) h.le⟩
      have hj : f j ≠ j := fun he => hi (congrArg Subtype.val (show j = i from inj he))
      have bound : base l ^ (wt i + 1) ≤ base l ^ wt j :=
        pow_le_pow_right₀ bp (strict j i hj hi h)
      rw [pow_succ] at bound
      rw [show w (f i) = _ from W j]
      have gap : 2 * (i.val.val : ℤ) + 1 < base l := by
        unfold base
        nlinarith [sq_nonneg ((l : ℤ) - 1), show (i.val.val : ℤ) < l by omega]
      nlinarith [mul_lt_mul_of_pos_left gap pos, mul_nonneg pos.le (Int.natCast_nonneg (f i).val)]
    · nlinarith [nn (f i), mul_le_mul_of_nonneg_left
        (show (i.val.val : ℤ) + 1 ≤ (f i).val by omega) pos.le]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have weak (j : r.Node) : 2 * cost j j + w j ≤ 2 * cost j (f j) + w (f j) := by
    by_cases e : f j = j
    · rw [e]
    exact (move j e).le
  have h := Finset.sum_lt_sum (fun j _ => weak j) ⟨i, Finset.mem_univ _, move i hi⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  omega

def cx (i : Fin l) (j : Fin n) : ℤ := base l ^ j.val * i.val
def cy (k : Fin m) (i : Fin l) : ℤ := base l ^ (m-k.val) * i.val

variable (r)

def cx' (i : r.Node) (a : Fin l) :=
  if h : r.Mark i then cx a (lane h) else 0

/-- Weight in determinant term with column assignment f,
row permutation p. -/
def charge (f : r.Node → Fin l) (p : Equiv.Perm r.Node) :=
  ∑ i, (r.cx' i (f i) + cy (r.row (p i)) (f i))

/-- Both X and Y contributions minimized in diagonal term;
unique minimum for their sum. -/
theorem priority (f : r.Node → Fin l) (p : Equiv.Perm r.Node)
    (inj : Function.Injective f)
    (rule : ∀ i, ¬ r.Mark i → f i = i)
    (low : r.charge f p ≤ r.charge Subtype.val 1) :
    f = Subtype.val ∧ p = 1 := by
  have x (ne : f ≠ Subtype.val) :
      ∑ i, r.cx' i i < ∑ i, r.cx' i (f i) := by
    have mark i (ne : f i ≠ i) : r.Mark i :=
      of_not_not fun h => ne (rule i h)
    refine priority_aux _ f inj
      (fun i => if h : r.Mark i then (lane h).val else 0)
      (fun i h _ => by rw [cx',dite_eq_left (mark i h),dite_eq_left (mark i h)]; rfl) ?_ ne
    intro i j hi hj lt
    rw [dite_eq_left (mark i hi),dite_eq_left (mark j hj)]
    exact Fin.val_fin_lt.mpr (lt_of_not_ge fun le =>
      lt.ne (r.xchain (lane_mem (mark i hi)) (lane_mem (mark j hj)) lt.le le).1)
  have y (ne : f ∘ p.symm ≠ Subtype.val) :
      ∑ i, cy (r.row i) i.val < ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    refine priority_aux (fun i => cy (r.row i)) _ (inj.comp p.symm.injective)
      (fun i => m-(r.row i).val) (fun _ _ _ => rfl) ?_ ne
    intro i j _ _ lt
    have : r.row i < r.row j := lt_of_not_ge fun le =>
      lt.ne (r.ychain (r.row_mem i) (r.row_mem j) lt.le le).1
    omega
  have reindex : (∑ i, cy (r.row (p i)) (f i)) =
      ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    conv => rhs; rw [←Equiv.sum_comp p]
    simp
  simp only [charge, Finset.sum_add_distrib, Equiv.Perm.one_apply,reindex] at low
  by_cases hp : f ∘ p.symm = Subtype.val
  · rw [hp,add_le_add_iff_right] at low
    have hf : f = Subtype.val := by_contra fun ne => (x ne).not_ge low
    rw [hf] at hp
    refine ⟨hf,Equiv.ext fun i => Subtype.ext ?_⟩
    simpa using (congrFun hp (p i)).symm
  · have ylt := y hp
    by_cases hf : f = Subtype.val
    · subst f; omega
    · have := x hf; omega

end Route
end Burke
end OAI.NumberTheory.EllipticRank.Apex

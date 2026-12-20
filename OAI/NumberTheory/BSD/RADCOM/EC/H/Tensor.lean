/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Cx
public import OAI.NumberTheory.BSD.RADCOM.EC.H.IsBC
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Flat tensor product comparison

A criterion that a pairing exhibits an additive group as a tensor product
of two modules. Used with cohomology; permits the target to have a different
base ring. We prove a single tensor product lemma for complexes suited to
both flat change of base ring and Künneth with a flat module of sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG
open Function TensorProduct

section

variable (R : Type*) [CommRing R] {M U V : Type*}
  [AddCommGroup M] [Module R M]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V']

/-- Tensor-product property. -/
def Paired (u : M → U → U') : Prop :=
  ∃ e : M ⊗[R] U ≃+ U', ∀ x y, e (x ⊗ₜ y) = u x y

namespace Paired

variable {R} {u : M → U → U'} {v : M → V → V'}

lemma flip (h : Paired R u) : Paired R (fun y x => u x y) := by
  obtain ⟨e,he⟩ := h
  exact ⟨(TensorProduct.comm R U M).toAddEquiv.trans e, fun _ _ => he _ _⟩

lemma right (h : Paired R u) (f : U →ₗ[R] V) (f' : U' →+ V')
    (comm : ∀ x y, f' (u x y) = v x (f y))
    (hf : Bijective f) (hf' : Bijective f') : Paired R v := by
  obtain ⟨e,he⟩ := h
  let l := LinearEquiv.ofBijective f hf
  refine ⟨((TensorProduct.congr (LinearEquiv.refl R M) l.symm).toAddEquiv.trans e).trans
    (AddEquiv.ofBijective f' hf'), ?_⟩
  intro x y
  change f' (e ((TensorProduct.congr (LinearEquiv.refl R M) l.symm) (x ⊗ₜ y))) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, he]
  exact (comm _ _).trans (congrArg (v x) (l.apply_symm_apply y))

lemma iff_bijective (f : M ⊗[R] U →+ U') (k : ∀ x y, f (x ⊗ₜ y) = u x y) :
    Paired R u ↔ Bijective f := by
  refine ⟨?_,fun h => ⟨AddEquiv.ofBijective f h,k⟩⟩
  rintro ⟨e,he⟩
  have eq : ⇑f = ⇑e := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
    | tmul => rw [k,he]
  rw [eq]
  exact e.bijective

lemma iff_isBC {S : Type*} [CommRing S] [Algebra R S] [Module S U']
    (f : U →ₛₗ[algebraMap R S] U') :
    Paired R (fun b : S => fun x => b • f x) ↔ IsBC f :=
  (iff_bijective (IsBC.linearize f).toAddMonoidHom (IsBC.linearize_tmul f)).trans
    IsBC.iff_linearize.symm

lemma pi {ι : Type*} [Finite ι] {P Q : ι → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Module R (P i)] [∀ i, AddCommGroup (Q i)]
    {p : ∀ i, M → P i → Q i} (h : ∀ i, Paired R (p i)) :
    Paired R (fun x (y : ∀ i, P i) i => p i x (y i)) := by
  classical
  cases nonempty_fintype ι
  choose e he using h
  exact ⟨(TensorProduct.piRight R R M P).toAddEquiv.trans (AddEquiv.piCongrRight e),
    fun _ _ => funext fun i => he i _ _⟩

def equiv (h : Paired R u) : M ⊗[R] U ≃+ U' := h.choose

lemma equiv_tmul (h : Paired R u) (x y) : h.equiv (x ⊗ₜ y) = u x y := h.choose_spec _ _

lemma natural (hu : Paired R u) (hv : Paired R v) (f : U →ₗ[R] V) (f' : U' →+ V')
    (comm : ∀ x y, f' (u x y) = v x (f y)) (z) :
    f' (hu.equiv z) = hv.equiv (f.lTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul => rw [equiv_tmul,comm,LinearMap.lTensor_tmul,equiv_tmul]

variable {W W' : Type*} [AddCommGroup W] [Module R W] [AddCommGroup W']
variable {w : M → W → W'}

lemma kernel [Module.Flat R M] (hv : Paired R v) (hw : Paired R w)
    (i : U →ₗ[R] V) (f : V →ₗ[R] W) (i' : U' →+ V') (f' : V' →+ W')
    (inj : Injective i) (inj' : Injective i') (ex : Exact i f) (ex' : Exact i' f')
    (ci : ∀ x y, i' (u x y) = v x (i y)) (cf : ∀ x y, f' (v x y) = w x (f y)) :
    Paired R u := by
  let a := hv.equiv.toAddMonoidHom.comp (i.lTensor M).toAddMonoidHom
  have ha : Exact a.toIntLinearMap f'.toIntLinearMap :=
    Exact.of_ladder_addEquiv_of_exact (AddEquiv.refl _) hv.equiv hw.equiv
      (f₁₂ := (i.lTensor M).toAddMonoidHom) (f₂₃ := (f.lTensor M).toAddMonoidHom)
      (g₁₂ := a) (g₂₃ := f') rfl (AddMonoidHom.ext (hv.natural hw _ _ cf))
      (Module.Flat.lTensor_exact (M := M) ex)
  have hb : Exact i'.toIntLinearMap f'.toIntLinearMap := ex'
  let e := LinearEquiv.ofInjective a.toIntLinearMap (hv.equiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := M) i inj))
  let d := LinearEquiv.ofInjective i'.toIntLinearMap inj'
  let r := LinearEquiv.ofEq _ _ (ha.linearMap_ker_eq.symm.trans hb.linearMap_ker_eq)
  refine ⟨((e.trans r).trans d.symm).toAddEquiv, ?_⟩
  intro x y
  change d.symm (r (e (x ⊗ₜ y))) = _
  apply d.symm_apply_eq.mpr
  exact Subtype.ext ((hv.equiv_tmul x (i y)).trans (ci x y).symm)

lemma cokernel (hu : Paired R u) (hv : Paired R v)
    (f : U →ₗ[R] V) (p : V →ₗ[R] W) (f' : U' →+ V') (p' : V' →+ W')
    (surj : Surjective p) (surj' : Surjective p') (ex : Exact f p) (ex' : Exact f' p')
    (cf : ∀ x y, f' (u x y) = v x (f y)) (cp : ∀ x y, p' (v x y) = w x (p y)) :
    Paired R w := by
  let ft := (f.lTensor M).toAddMonoidHom
  let pt := (p.lTensor M).toAddMonoidHom
  let q := p'.comp hv.equiv.toAddMonoidHom
  have et : Exact ft.toIntLinearMap pt.toIntLinearMap := lTensor_exact M ex surj
  have eq : Exact ft.toIntLinearMap q.toIntLinearMap :=
    Exact.of_ladder_addEquiv_of_exact' hu.equiv hv.equiv (AddEquiv.refl W')
      (f₁₂ := ft) (f₂₃ := q) (AddMonoidHom.ext (hu.natural hv _ _ cf)) rfl ex'
  let e := et.linearEquivOfSurjective (LinearMap.lTensor_surjective M surj)
  let d := eq.linearEquivOfSurjective (surj'.comp hv.equiv.surjective)
  refine ⟨(e.symm.trans d).toAddEquiv, ?_⟩
  intro x y
  obtain ⟨z,rfl⟩ := surj y
  rw [← cp, ← LinearMap.lTensor_tmul]
  change d (e.symm (e (Submodule.Quotient.mk (x ⊗ₜ z)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg p' (hv.equiv_tmul _ _)

lemma retract (hu : Paired R u)
    (i : V →ₗ[R] U) (i' : V' →+ U') (r : U →ₗ[R] V) (r' : U' →+ V')
    (ri : LeftInverse r i) (ri' : LeftInverse r' i')
    (ci : ∀ x y, i' (v x y) = u x (i y)) (cr : ∀ x y, r' (u x y) = v x (r y)) :
    Paired R v := by
  let a : M ⊗[R] V →+ V' :=
    r'.comp (hu.equiv.toAddMonoidHom.comp (i.lTensor M).toAddMonoidHom)
  have tmul (x y) : a (x ⊗ₜ y) = v x y := by
    change r' (hu.equiv (i.lTensor M (x ⊗ₜ y))) = _
    rw [LinearMap.lTensor_tmul, equiv_tmul, cr, ri]
  refine (iff_bijective _ tmul).mpr ⟨?_,?_⟩
  · have h (z) : i' (a z) = hu.equiv (i.lTensor M z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ h k => simp only [map_add,h,k]
      | tmul => rw [tmul,ci,LinearMap.lTensor_tmul,equiv_tmul]
    have k : LeftInverse (r.lTensor M) (i.lTensor M) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add _ _ e d => simp only [map_add,e,d]
      | tmul => rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,ri]
    intro x y e
    exact k.injective (hu.equiv.injective (by rw [← h, ← h, e]))
  · have h (z) : a (r.lTensor M z) = r' (hu.equiv z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ h k => simp only [map_add,h,k]
      | tmul => rw [LinearMap.lTensor_tmul,tmul,equiv_tmul,cr]
    intro y
    obtain ⟨z,rfl⟩ := (ri'.surjective.comp hu.equiv.surjective) y
    exact ⟨_,h z⟩

end Paired
end

universe u
namespace Cx

variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {A : Cx.{u} R} {B : Cx.{u} S}

private lemma exact_Z (A : Cx.{u} R) (n : ℕ) :
    Exact (A.Z n).subtype (A.d n) :=
  fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩

private def diffZ (A : Cx.{u} R) (n : ℕ) : A.obj n →ₗ[R] A.Z (n+1) :=
  (A.d n).codRestrict _ (fun x => A.dd x)

private lemma exact_cl (A : Cx.{u} R) (n : ℕ) :
    Exact (diffZ A n) (A.cl (n+1)) := by
  intro x
  rw [cl_succ_zero_iff]
  exact ⟨fun ⟨y,h⟩ => ⟨y,Subtype.ext h⟩, by rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩⟩

/-- A flat tensor pairing on cochains induces one on cohomology. -/
lemma paired_h [Module.Flat R M] (a : M → A.Map φ B)
    (paired : ∀ n, Paired R (fun x y => (a x).f n y)) (n : ℕ) :
    Paired R (fun x y => (a x).h n y) := by
  have hz (n) : Paired R (fun x y => (a x).z n y) :=
    (paired n).kernel (paired (n+1)) (A.Z n).subtype (A.d n)
      (B.Z n).subtype.toAddMonoidHom (B.d n).toAddMonoidHom
      Subtype.val_injective Subtype.val_injective (exact_Z A n) (exact_Z B n)
      (fun _ _ => rfl) (fun x y => (a x).commute y)
  cases n with
  | zero =>
    exact (hz 0).right (A.cl 0) (B.cl 0).toAddMonoidHom
      (fun x y => ((a x).h_cl y).symm)
      ⟨A.cl_zero_inj,A.cl_surj 0⟩ ⟨B.cl_zero_inj,B.cl_surj 0⟩
  | succ n =>
    exact (paired n).cokernel (hz (n+1)) (diffZ A n) (A.cl _)
      (diffZ B n).toAddMonoidHom (B.cl _).toAddMonoidHom
      (A.cl_surj _) (B.cl_surj _) (exact_cl A n) (exact_cl B n)
      (fun x y => Subtype.ext ((a x).commute y)) (fun x y => ((a x).h_cl y).symm)

private def scaleMap (a : A.Map φ B) (s : S) : A.Map φ B where
  f n := s • a.f n
  commute x := by rw [LinearMap.smul_apply,map_smul,a.commute]; rfl

lemma Map.bc [Algebra R S] [Module.Flat R S] (a : A.Map (algebraMap R S) B)
    (h : ∀ n, IsBC (a.f n)) (n : ℕ) : IsBC (a.h n) := by
  rw [← Paired.iff_isBC, ← show (fun s y => (scaleMap a s).h n y) = _ from
    funext fun s => funext fun y => Map.h_smul (b := a) (r := s) (fun _ => rfl) y]
  exact paired_h _ (fun i => (Paired.iff_isBC _).mpr (h i)) n

end Cx
end OAI.NumberTheory.BSD.RADCOM.AG

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Palette
import OAI.NumberTheory.RankCircuits.XL.Seed.Block
import OAI.NumberTheory.RankCircuits.XL.Seed.Amplifier
import OAI.NumberTheory.RankCircuits.XL.Seed.Split
import OAI.NumberTheory.BSD.RADCOM.ST.CycloLift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter
variable {K : Type} [Field K] [NumberField K]

lemma Hum.signal [Ells] [IsTotallyComplex K] (χ : Hum K) {z} (m : z ∈ χ.tones) :
    Score (fun p ↦ (χ.order : ℂ) * ∑ b : Emb K,
      if fr p ∈ b.den then (if χ.val b (fr p) = z then 1 else 0) else 0) 1 := by
  obtain ⟨S,h⟩ := off_finset χ.usual
  let t : Nat.Primes := ⟨2,by decide⟩
  have q := Ells.law (χ := χ) (Finset.insert_nonempty t S)
    (fun _ e ↦ h _ (fun k ↦ e (Finset.mem_insert_of_mem k)))
  have d := Score.mul (q.density ⟨z,m⟩) (χ.order : ℂ)
  rw [Complex.ofReal_inv,Complex.ofReal_natCast,← Hum.order,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr χ.order_pos.ne')] at d
  refine d.congr ((glassy K).mono fun p g ↦ ?_)
  beta_reduce
  rw [← g.sum_fixed]
  congr 1
  refine Finset.sum_congr rfl (fun b _ ↦ if_ctx_congr Iff.rfl ?_ (fun _ ↦ rfl))
  intro e
  rw [Subtype.ext_iff,χ.palette_val,χ.atom,χ.ping_eq g _ rfl,(g.fixed _).mp e,pow_one]
  rfl

theorem fillScout [Ells] : Scout where
  score {G} _ _ _ π lc surj g dark := by
    let H := Subgroup.zpowers g
    have gm : g ∈ H := Subgroup.mem_zpowers _
    obtain ⟨K,f,n,a,h⟩ := room π lc H 1
    have := h.night dark
    obtain ⟨ν,inj,-⟩ := Cant.spin g _ (twine_order (orderOf_pos g))
    obtain ⟨χ,e⟩ := h.hum lc ν
    have fix (x) : x ∈ a.den ↔ π x ∈ H := by simpa using h x
    have tone (x) (m : x ∈ H) : ν.val x ∈ χ.tones := by
      obtain ⟨t,rfl⟩ := surj x
      have d := (fix _).mpr m
      simpa [e t d] using χ.tone d
    let P (x : H) : χ.tones := ⟨_,tone x.val x.prop⟩
    have bij : Function.Bijective P := by
      refine ⟨fun x y t ↦ Subtype.ext (inj x.prop y.prop (congrArg Subtype.val t)), fun z ↦ ?_⟩
      obtain ⟨x,m,r⟩ := χ.hits a z
      refine ⟨⟨_,(fix x).mp m⟩, Subtype.ext ?_⟩
      change ν.val (π x) = z.val
      simpa [e x m] using r
    have ord : Nat.card H = χ.order := Nat.card_congr (Equiv.ofBijective P bij)
    refine (χ.signal (tone g gm)).congr (Eventually.of_forall (fun p ↦ ?_))
    let u (z) : ℂ := if z = ν.val g then 1 else 0
    have s := h.sum ν u e (fr p)
    rw [block_all surj,ord,nsmul_eq_mul] at s
    have pulse (x) : ν.pulse u x = if x = g then 1 else 0 := by
      by_cases m : x ∈ H
      · rw [Cant.pulse,ite_eq_left m]
        exact if_congr ⟨inj m gm,congrArg _⟩ rfl rfl
      · rw [Cant.pulse,ite_eq_right m,ite_eq_right (ne_of_mem_of_not_mem gm m).symm]
    simp_rw [pulse] at s
    exact s.symm

lemma prime_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  (Set.finite_Iic n).preimage (f := fun p : Nat.Primes ↦ p.val) (fun _ _ _ _ ↦ Subtype.ext)
    |>.subset (fun p h ↦ show p.val ≤ n from not_lt.mp h)

theorem fillChebot [Scout] : Chebot where
  often g S hs n := by
    obtain ⟨K,f,j,a,m,normal⟩ :=
      Emb.surround {x | g*x ∈ S} ((continuous_const.mul continuous_id).continuousAt
        (by simpa using hs))
    have := a.den.quotient_finite_of_isOpen a.den_open
    have := QuotientGroup.discreteTopology a.den_open
    let := Fintype.ofFinite (GQ ⧸ a.den)
    let π := QuotientGroup.mk' a.den
    have lc : IsLocallyConstant π := (IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk
    obtain ⟨H,_,_,τ,r,bad,ht,hs,_,comm,size,unique,dark⟩ :=
      BSD.RADCOM.cycloLift π lc (QuotientGroup.mk'_surjective _) 1
    have : Nontrivial r.ker := Finite.one_lt_card_iff_nontrivial.mp size
    obtain ⟨k,ne⟩ := exists_ne (1 : r.ker)
    obtain ⟨h,eq,ok⟩ : ∃ h, r h = π g ∧ ¬bad h := by
      by_cases b : bad (τ g)
      · have same : r (τ g * k) = r (τ g) := by rw [map_mul, show r k = 1 from k.prop, mul_one]
        exact ⟨_,same.trans (comm g),fun e =>
          ne (Subtype.ext (mul_eq_left.mp (unique _ _ e b same)))⟩
      exact ⟨_,comm g,b⟩
    have sc := Scout.score τ ht hs h (dark _ ok)
    obtain ⟨p,hp,big⟩ := ((sc.freq (by simp)).and_eventually (prime_gt n)).exists
    refine ⟨p,big,?_⟩
    by_contra! hy
    refine hp (Finset.sum_eq_zero fun y _ => ite_eq_right fun e => ?_)
    obtain ⟨u,rfl⟩ := hs y
    have he : π g = π (u⁻¹ * fr p * u) := by
      rw [← comm (u⁻¹ * fr p * u), map_mul τ, map_mul τ, map_inv τ, e, eq]
    have t : g * (g⁻¹ * (u⁻¹ * fr p * u)) ∈ S := m (QuotientGroup.eq.mp he)
    exact hy u⁻¹ (by simpa [fr] using t)

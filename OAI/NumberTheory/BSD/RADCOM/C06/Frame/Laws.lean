/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Action
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrMetric
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

open Sheet

section
variable {T : Tower} {C : Sheet} (F : Frame T C) (Ω : Set Pos)

/-- Extending arrows to G jointly detect on default. -/
def Detected (G : Frame T C) : Prop :=
  ∀ U ≤ (F.obj 0).full, (∀ f, F.Ent Ω G f → U ≤ f.ker) → U = ⊥

/-- Extending arrows from G jointly generate default. -/
def Generated (G : Frame T C) : Prop :=
  ∀ U ≤ (F.obj 0).full, (∀ f, G.Ent Ω F f → f.im ≤ U) → U = (F.obj 0).full

/-- Y's ranks against probes v disjoint from p are r times those
of F at disjoint union of u and v. -/
def Fresh [C.Length] (p : Finset Pos) (u : HMat ℕ) (Y : Frame T C) (r : ℝ) : Prop :=
  ∀ ⦃q : Finset Pos⦄, (↑q : Set Pos) ⊆ Ω → Disjoint p q →
    ∀ ⦃v⦄, Ok q v → Y.r v = r * F.r (u+v)

end

/-- Basic frame theory. -/
class Laws (T : Tower) (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length] : Prop where
  rank_mono {F : Frame T C} {Ω u v} :
    F.Valid Ω → Good Ω u → Good Ω v → u ≤ v → F.r u ≤ F.r v
  rank_scale {F : Frame T C} {Ω} {p q : Finset Pos} {u v} :
    F.Ready Ω → (↑p : Set Pos) ⊆ Ω → (↑q : Set Pos) ⊆ Ω → Disjoint p q →
    Ok p u → Ok q v → ∀ {t : ℚ}, 0 < t →
      F.r (scale p u t + v) = (t:ℝ) ^ p.card * F.r (u+v)
  tame_of_le {F G : Frame T C} {Ω} :
    F.Valid Ω → G.Ready Ω → (∀ u, Good Ω u → F.r u ≤ G.r u) → F.Tame Ω
  closed_ent {F G : Frame T C} {Ω} :
    F.Valid Ω → G.Valid Ω → IsClosed {f | F.Ent Ω G f}
  tensor_valid {F : Frame T C} {Ω} : F.Valid Ω → ∀ X, (F.tensor X).Valid Ω
  tensor_ready {F : Frame T C} {Ω} : F.Ready Ω → ∀ X, (F.tensor X).Ready Ω
  closed_sample (Ω : Set Pos) :
    IsClosed {s | ∃ F : Frame T C, F.Ready Ω ∧ F.sample Ω = s}
  fresh_mono {F : Frame T C} {c} {p : Finset Pos} {u} :
    F.Ready (cloud c) → (↑p : Set Pos) ⊆ cloud c → Ok p u →
    ∃ (Y : Frame T C) (r : ℝ), Y.Ready (cloud c) ∧ 0 < r ∧
      F.Fresh (cloud c) p u Y r ∧ Y.Detected (cloud c) F
  fresh_epi {F : Frame T C} {c} {p : Finset Pos} {u} :
    F.Ready (cloud c) → (↑p : Set Pos) ⊆ cloud c → Ok p u →
    ∃ (Y : Frame T C) (r : ℝ), Y.Ready (cloud c) ∧ 0 < r ∧
      F.Fresh (cloud c) p u Y r ∧ Y.Generated (cloud c) F

/-- Supplies basic theory. -/
class Theory : Prop where
  build [UPTheory] (T : Tower) [T.Laws] (C : Sheet)
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Compatible KB] [C.Biexact]
    [C.Length] [C.ProductLength] [C.Complete] [C.Sat] : Laws T C


variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Tensor] [C.Length] [Laws T C]
  {F G : Frame T C} {Ω : Set Pos}

lemma Valid.r_mono (h : F.Valid Ω) {u v} (hu : Good Ω u) (hv : Good Ω v)
    (hle : u ≤ v) : F.r u ≤ F.r v :=
  Laws.rank_mono h hu hv hle

lemma Valid.ready_of_le (h : F.Valid Ω) (hg : G.Ready Ω)
    (hle : ∀ u, Good Ω u → F.r u ≤ G.r u) : F.Ready Ω :=
  ⟨h, Laws.tame_of_le h hg hle⟩

lemma Valid.tensor (h : F.Valid Ω) (X) : (F.tensor X).Valid Ω :=
  Laws.tensor_valid h X

lemma Ready.tensor (h : F.Ready Ω) (X) : (F.tensor X).Ready Ω :=
  Laws.tensor_ready h X

lemma exists_rank_bound (T : Tower) (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length]
    [Laws T C] {u} (hu : Good Ω u) :
    ∃ r : ℝ, 0 < r ∧ ∀ F : Frame T C, F.Ready Ω → F.r u ≤ r * F.r 0 := by
  obtain ⟨p,hp,hok⟩ := hu
  obtain ⟨t,ht,hle⟩ := hok.exists_le_radial
  refine ⟨(t:ℝ) ^ p.card, pow_pos (Rat.cast_pos.mpr ht) _, fun F h => ?_⟩
  rw [← h.tame hp t ht]
  exact h.valid.r_mono (hok.good hp) ((ok_radial _ ht).good hp) hle

end OAI.NumberTheory.BSD.RADCOM.SF.Frame

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Layout
public import OAI.NumberTheory.RankCircuits.Window.Cell.Reward

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open Window MeasureTheory

structure Tile (a : ℝ) where
  i : Fin 2
  ok :
    let r := i.val * width - Palette.wrap a
    max r 0 < min (r + width) width

namespace Tile

variable {a : ℝ}

theorem inj : Function.Injective (i (a:=a)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases h
  rfl

instance : Fintype (Tile a) := Fintype.ofInjective i inj

theorem card : Fintype.card (Tile a) ≤ 2 := by
  simpa using Fintype.card_le_of_injective (@i a) inj

variable (t : Tile a)

def base := t.i.val * width - Palette.wrap a
def lo := max t.base 0
def hi := min (t.base + width) width
def start := t.lo - t.base
def tile := Set.Ioc t.lo t.hi

theorem len : 0 < t.hi-t.lo ∧ t.hi-t.lo ≤ width := by
  have h : t.lo < t.hi := t.ok
  constructor <;> cash unfold [lo,hi]

theorem start_mem : 0 ≤ t.start ∧ t.start ≤ width := by
  constructor <;> cash [t.len] unfold [start,lo,hi]

theorem mem {x} (h : x ∈ t.tile) : x ∈ band ∧ Palette.wrap (x + a) = x - t.base := by
  change t.lo < x ∧ x ≤ t.hi at h
  refine ⟨⟨by cash unfold [lo], by cash unfold [hi]⟩, ?_⟩
  obtain ⟨-,z,hz⟩ := (toIocMod_eq_iff width_pos).mp
    (show toIocMod width_pos 0 a = Palette.wrap a from rfl)
  apply (toIocMod_eq_iff width_pos).mpr
  refine ⟨⟨by cash unfold [lo], by cash unfold [hi]⟩, z + t.i.val, ?_⟩
  rw [zsmul_eq_mul] at hz ⊢
  push_cast
  cash unfold [base]

theorem separate (u : Tile a) {x} (ht : x ∈ t.tile) (hu : x ∈ u.tile) : t = u := by
  apply inj
  apply Fin.ext
  cash [(t.mem ht).2,(u.mem hu).2,width_pos] unfold [base] over ℝ

theorem cover (a : ℝ) {x} (hx : x ∈ band) : ∃ t : Tile a, x ∈ t.tile := by
  change 0 < x ∧ x ≤ width at hx
  have ha : 0 < Palette.wrap a ∧ Palette.wrap a ≤ width := Palette.wrap_mem a
  obtain ⟨i,h⟩ : ∃ i : Fin 2,
      i.val * width < x + Palette.wrap a ∧ x + Palette.wrap a ≤ i.val * width + width := by
    by_cases h : x + Palette.wrap a ≤ width
    · exact ⟨0,by simp only [Fin.val_zero,Nat.cast_zero]; constructor <;> cash⟩
    · exact ⟨1,by simp only [Fin.val_one,Nat.cast_one,one_mul]; constructor <;> cash⟩
  have l : max (i.val*width-Palette.wrap a) 0 < x := by rw [max_lt_iff]; constructor <;> cash
  have r : x ≤ min (i.val*width-Palette.wrap a+width) width := by rw [le_min_iff]; constructor <;> cash
  exact ⟨⟨i,l.trans_le r⟩,l,r⟩

end Tile

structure Scene where
  X : ℝ
  big : 1 ≤ X

theorem exp_two {t : ℝ} (ht : t ≤ width) : exp t ≤ 2 := by
  rw [← le_log_iff_exp_le (by norm_num)]
  cash [one_sub_inv_le_log_of_pos (x:=2) (by norm_num)] unfold [width]

structure Cell where
  x : ℝ
  a : Style
  m : ℝ
  pos : 0 < m

namespace Cell

variable (C : Cell)

def echo (e : Return) : Cell where
  x := C.x - e.gap
  a := C.a
  m := C.m * exp (-e.gap/2)
  pos := mul_pos C.pos (exp_pos _)

def box (t : ℝ) := Set.Ioc (t+C.x) (t+C.x+width)

variable (S : Scene)

abbrev Tiles := Tile C.a

def strip (t : ℝ) (u : C.Tiles) : Strip where
  x := t + C.x + u.lo
  ℓ := u.hi - u.lo
  m := C.m * (exp (-u.start) / Palette.norm)
  C := exp (u.start/2) * (2*S.X^4)
  b := bank S.X * exp (u.start/2)
  pos := u.len.1
  short := u.len.2
  weight := mul_pos C.pos (div_pos (exp_pos _) Palette.norm_pos)
  clip := by have hx := zero_lt_one.trans_le S.big; positivity
  bank := by
    have h := one_le_exp (show 0 ≤ u.start/2 by cash [u.start_mem])
    cash [one_le_pow₀ (n:=4) S.big] unfold [Window.bank]

variable (t : ℝ) (u : C.Tiles)

theorem strip_echo (e : Return) :
    e.Pair (C.strip S t u) ((C.echo e).strip S t u) where
  x := by simp [strip,echo]; cash
  ℓ := rfl
  m := by simp [strip,echo]; cash
  C := rfl
  b := rfl

theorem strip_band (x) : x ∈ (C.strip S t u).band ↔ x-(t+C.x) ∈ u.tile := by
  simp [Strip.band,strip,Tile.tile]
  constructor <;> intro h <;> constructor <;> cash

theorem strip_sub : (C.strip S t u).band ⊆ C.box t := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := (u.mem ((C.strip_band ..).mp hx)).1
  constructor <;> cash

theorem strip_sep (v : C.Tiles) {x}
    (hu : x ∈ (C.strip S t u).band) (hv : x ∈ (C.strip S t v).band) : u = v :=
  u.separate _ ((C.strip_band ..).mp hu) ((C.strip_band ..).mp hv)

theorem strip_cover {x} (hx : x ∈ C.box t) :
    ∃ w, x ∈ (C.strip S t w).band := by
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨w,hw⟩ := Tile.cover C.a (x:=x-(t+C.x)) (by constructor <;> cash)
  exact ⟨w,(C.strip_band ..).mpr hw⟩

theorem profiles {x} (hx : x ∈ (C.strip S t u).band) :
    let a := Palette.atStyle (x-(t+C.x)) C.a
    (C.strip S t u).f x = C.m * Palette.f a ∧
    (C.strip S t u).bankAt x = Palette.b S.X a ∧
    (C.strip S t u).clipAt x = Palette.C S.X a := by
  have he : Palette.wrap (x-(t+C.x)+C.a) = u.start + (x - (t+C.x+u.lo)) := by
    rw [(u.mem ((C.strip_band ..).mp hx)).2]
    cash unfold [Tile.start]
  simp only [Strip.f,Strip.bankAt,Strip.clipAt,strip,Palette.f,Palette.b,
    Palette.C,Palette.z,Palette.atStyle,Palette.wrap_wrap]
  rw [he,neg_add,neg_sub,add_div,exp_add,exp_add]
  exact ⟨by cash,by cash,by cash⟩

theorem strip_amp :
    (C.strip S t u).m ≤ C.m * 2 := by
  have h : exp (-u.start) ≤ 1 := exp_le_one_iff.mpr (by cash [u.start_mem])
  change C.m * (exp (-u.start) / Palette.norm) ≤ _
  cash [C.pos,Palette.norm_ge]

theorem strip_bank : (C.strip S t u).b ≤ bank S.X * 2 :=
  mul_le_mul_of_nonneg_left (exp_two (by cash [u.start_mem])) (bank_nonneg _)

theorem strip_C : (2*S.X^4) ≤ (C.strip S t u).C :=
  le_mul_of_one_le_left (by positivity) (one_le_exp (by cash [u.start_mem]))

theorem strip_ends :
    t + C.x ≤ (C.strip S t u).x ∧
    (C.strip S t u).x + (C.strip S t u).ℓ ≤ t + C.x + width := by
  simp only [strip,Tile.lo,Tile.hi]
  constructor <;> cash

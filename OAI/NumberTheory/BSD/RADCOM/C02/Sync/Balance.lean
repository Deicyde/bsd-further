/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Match
import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Approximate balancing by gates on powers
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter

open Finset
open scoped BigOperators

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

/-- A family of points. -/
abbrev Pool (W : Web F) := ∀ A, Set (W A)

omit [Lat W] in
/-- Gate stability. -/
def Acts (P : Pool W) : Prop :=
  ∀ {A B : F} (g : A ⟶ᵍ B) {x}, x ∈ P A → g ▷ᵍ x ∈ P B

omit [Lat W] in
lemma Acts.packet {P : Pool W} (h : Acts P) {x : W A} {y : W B} (hx : x ∈ P A)
    (e : packet x = packet y) : y ∈ P B := by
  obtain ⟨g, rfl⟩ := packet_eq.mp e
  exact h g hx

/-- Basic stability. -/
structure Stable (P : Pool W) : Prop where
  zero (A : F) : 0 ∈ P A
  ten {A B : F} {x : W A} {y : W B} : x ∈ P A → y ∈ P B → x ⊗ᵍ y ∈ P _
  acts : Acts P

variable {P : Pool W}

def Stable.monoid (h : Stable P) : AddSubmonoid (Packet W) where
  carrier := {p | ∃ (A : F) (x : W A), x ∈ P A ∧ packet x = p}
  zero_mem' := ⟨_, _, h.zero _, packet_zero⟩
  add_mem' := by
    rintro _ _ ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    exact ⟨_, _, h.ten hx hy, rfl⟩


omit [Lat W] in
lemma Stable.mem (h : Stable P) (x : W A) : packet x ∈ h.monoid ↔ x ∈ P A :=
  ⟨by rintro ⟨_, _, hy, e⟩; exact Acts.packet h.acts hy e, fun hx => ⟨_, _, hx, rfl⟩⟩

variable [Copies F] [Blocks W]

/-- Sublinear squared error when balancing against a deterministic word. -/
theorem balance (h : Stable P)
    (pad : ∀ (J : Slots) (t : J → ℝ), stack J (fun j => (anchor (t j) : W F.unit)) ∈ P _)
    (I : Slots) (x : I → W A) (hx : ∀ i, x i ∈ P _) (hc : ∀ i, Center (dev (x i)))
    (n : ℕ) :
    let N := n * Fintype.card I
    ∃ (D : F), ∃ y ∈ P _,
      dist (powPt (stack I x) N ⊗ᵍ W.o D) y ^ 2 ≤ √N * ∑ i, size (dev (x i)) ^ 2 := by
  intro N
  obtain ⟨D, y, J, t, ey, d⟩ := Match.stack_words I x hc n
  refine ⟨D, y, ?_, d⟩
  rw [← h.mem, ey]
  exact add_mem ((h.mem _).mpr (pad J t)) (add_mem
    (nsmul_mem (sum_mem (fun i _ => (h.mem _).mpr (hx i))) _)
    ((h.mem _).mpr (h.zero _)))

/-! ## Closing a pool under stack -/

def Mixes (P : Pool W) : Prop :=
  ∀ {A : F} (I : Slots) (g : I.GLQ) {x}, x ∈ P (F.copy I ▣ A) → mix I g x ∈ P _

def Stacks (P : Pool W) : Prop :=
  ∀ {A : F} (I : Slots) {x}, (∀ i, x i ∈ P A) → stack I x ∈ P _

def Scales [Conic W] (P : Pool W) : Prop :=
  ∀ {A : F} (s : ℝ) {x}, x ∈ P A → dil s x ∈ P A

inductive Bent (P : Pool W) : ∀ {A}, W A → Prop
  | seed {A : F} {x} : x ∈ P A → Bent P x
  | act {A B : F} (g : A ⟶ᵍ B) {x} : Bent P x → Bent P (g ▷ᵍ x)
  | remix {A : F} (I : Slots) (g : I.GLQ) {x : W (F.copy I ▣ A)} :
      Bent P x → Bent P (mix I g x)

def bend (P : Pool W) : Pool W := fun _ => {x | Bent P x}

lemma bend_acts : Acts (bend P) := fun g _ h => Bent.act g h

lemma bend_mixes : Mixes (bend P) := fun I g _ h => Bent.remix I g h

lemma bend_scales [Conic W] (h : Scales P) : Scales (bend P) := by
  intro A s x hx
  change Bent P x at hx
  induction hx with
  | seed hx => exact Bent.seed (h s hx)
  | act g _ ih => rw [← act_dil]; exact Bent.act g ih
  | remix I g _ ih => rw [← mix_dil]; exact Bent.remix I g ih

lemma le_bend : P ≤ bend P := fun _ _ h => Bent.seed h

lemma bend_le {Q : Pool W} (a : Acts Q) (m : Mixes Q) (h : P ≤ Q) : bend P ≤ Q := by
  intro A x hx
  change Bent P x at hx
  induction hx with
  | seed hx => exact h _ hx
  | act g _ ih => exact a g ih
  | remix I g _ ih => exact m I g ih

lemma Bent.ten {x : W A} (hx : Bent P x) (y : W B)
    (h : ∀ {A} {z}, z ∈ P A → Bent P (z ⊗ᵍ y)) : Bent P (x ⊗ᵍ y) := by
  induction hx with
  | seed hx => exact h hx
  | act g _ ih => simpa using Bent.act (g ⊠ᵍ F.id B) ih
  | @remix A I g x _ ih =>
    have k := Bent.remix I g (Bent.act (F.assoc _ _ _) ih)
    rw [Blocks.mix_ten] at k
    simpa using Bent.act (F.assoc _ _ _)⁻¹ᵍ k

lemma Bent.swap {x : W A} {y : W B} (h : Bent P (x ⊗ᵍ y)) :
    Bent P (y ⊗ᵍ x) := by simpa using Bent.act (F.swap _ _) h

lemma bend_stable (z : ∀ A, 0 ∈ P A)
    (t : ∀ {A B} {x y}, x ∈ P A → y ∈ P B → Bent P (x ⊗ᵍ y)) : Stable (bend P) where
  zero A := Bent.seed (z A)
  acts := bend_acts
  ten hx hy := Bent.ten hx _ (fun hx' => (Bent.ten hy _ (fun hy' => t hy' hx')).swap)

inductive Stacked (P : Pool W) : ∀ {A}, W A → Prop
  | seed {A : F} {x} : x ∈ P A → Stacked P x
  | make {A : F} (I : Slots) {x} : (∀ i, x i ∈ P A) → Stacked P (stack I x)

def stacked (P : Pool W) : Pool W := fun _ => {x | Stacked P x}

lemma stacked_scales [Conic W] (s : Scales P) : Scales (stacked P) := by
  intro A t x hx
  cases hx with
  | seed hx => exact Stacked.seed (s t hx)
  | make I hx => rw [← stack_dil]; exact Stacked.make I (fun i => s t (hx i))

lemma stack_ten_bent (h : Stable P) (I : Slots) {x} {y} (hx : ∀ i, x i ∈ P A)
    (hy : y ∈ P B) : Bent (stacked P) (stack I x ⊗ᵍ y) := by
  refine Acts.packet bend_acts (le_bend _ (Stacked.make I (fun i => h.ten (hx i) hy))) ?_
  exact packet_stack_ten I x y

lemma stable_step (h : Stable P) : Stable (bend (stacked P)) := by
  apply bend_stable (fun A => Stacked.seed (h.zero A))
  intro A B x y hx hy
  rcases hx with hw | ⟨I, hw⟩ <;> rcases hy with hz | ⟨J, hz⟩
  · exact Bent.seed (Stacked.seed (h.ten hw hz))
  · exact (stack_ten_bent h J hz hw).swap
  · exact stack_ten_bent h I hw hz
  · exact Acts.packet bend_acts (le_bend _ (Stacked.make (I.prod J)
      (fun ij => h.ten (hw ij.1) (hz ij.2)))) (packet_cross ..)

def climb (Ps : ℕ → Pool W) : Pool W := fun A => {x | ∃ n, x ∈ Ps n A}

lemma stacks_climb {Ps : ℕ → Pool W} (m : Monotone Ps)
    (h : ∀ n {A} (I : Slots) {x}, (∀ i, x i ∈ Ps n A) → stack I x ∈ climb Ps _) :
    Stacks (climb Ps) := by
  intro A I x hx
  choose n hn using hx
  exact h (univ.sup n) I (fun i => m (le_sup (f := n) (mem_univ i)) A (hn i))

omit [Lat W] [Copies F] [Blocks W] in
lemma acts_climb {Ps : ℕ → Pool W} (h : ∀ n, Acts (Ps n)) : Acts (climb Ps) := by
  rintro A B g x ⟨n, hx⟩
  exact ⟨n, h n g hx⟩

lemma mixes_climb {Ps : ℕ → Pool W} (h : ∀ n, Mixes (Ps n)) : Mixes (climb Ps) := by
  rintro A I g x ⟨n, hx⟩
  exact ⟨n, h n I g hx⟩

omit [Copies F] [Blocks W] in
lemma scales_climb [Conic W] {Ps : ℕ → Pool W} (h : ∀ n, Scales (Ps n)) :
    Scales (climb Ps) := by
  rintro A s x ⟨n, hx⟩
  exact ⟨n, h n s hx⟩

variable [Conic W]

/-- Closing under stacks within an ambient family admitting balanced growth. -/
theorem stack_pool {S Fine : Pool W}
    (zero : ∀ A, 0 ∈ S A) (ten : ∀ {A B} {x y}, x ∈ S A → y ∈ S B → x ⊗ᵍ y ∈ S _)
    (sc : Scales S) (le : S ≤ Fine) (act : Acts Fine) (mx : Mixes Fine)
    (grow : ∀ P, Stable P → S ≤ P → P ≤ Fine →
      ∀ {A} (I : Slots) {x}, (∀ i, x i ∈ P A) → stack I x ∈ Fine _) :
    ∃ P, S ≤ P ∧ P ≤ Fine ∧ Stable P ∧ Mixes P ∧ Scales P ∧ Stacks P := by
  let Ps : ℕ → Pool W := Nat.rec (bend S) (fun _ p => bend (stacked p))
  have mon : Monotone Ps := monotone_nat_of_le_succ (fun n _ _ h => Bent.seed (Stacked.seed h))
  have sl n : S ≤ Ps n := le_trans le_bend (mon (Nat.zero_le n))
  have st n : Stable (Ps n) := by
    induction n with
    | zero => exact bend_stable zero (fun hx hy => Bent.seed (ten hx hy))
    | succ n ih => exact stable_step ih
  have fl n : Ps n ≤ Fine := by
    induction n with
    | zero => exact bend_le act mx le
    | succ n ih =>
      change bend (stacked (Ps n)) ≤ Fine
      apply bend_le act mx
      intro A x hx
      cases hx with
      | seed hx => exact ih _ hx
      | make I hx => exact grow _ (st n) (sl n) ih I hx
  refine ⟨climb Ps, fun _ _ hx => ⟨0, sl 0 _ hx⟩, ?_, ?_,
    mixes_climb ?_, scales_climb ?_, stacks_climb mon ?_⟩
  · rintro A x ⟨n, hx⟩
    exact fl n _ hx
  · refine ⟨fun A => ⟨0, (st 0).zero A⟩, ?_, acts_climb (fun n => (st n).acts)⟩
    rintro A B x y ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨max n m, (st _).ten (mon (le_max_left ..) _ hx) (mon (le_max_right ..) _ hy)⟩
  · rintro (_|n) <;> exact bend_mixes
  · intro n
    induction n with
    | zero => exact bend_scales sc
    | succ n ih => exact bend_scales (stacked_scales ih)
  · exact fun n _ I _ hx => ⟨n+1, Bent.seed (Stacked.make I hx)⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Sync

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Invoice
public import OAI.NumberTheory.RankCircuits.Collision.Encore
public import OAI.NumberTheory.RankCircuits.Assembly.Dance

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

open ScaleSeq St SQ Collision Ballet
variable {ε : ℝˢ} (p : Pace ε) (d : Recipe) (q : Strip)
local notation "ι" => z.main.G.ofReal
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε
local notation "obj" => z.main.X (q.slot ε)
local notation "body" => z.torque.body (q.slot ε) 0


section
omit [PlaceAPI]

lemma budget_ok (i : d.Reg) : 0 < budget q i ∧ budget q i ≤ d.radius q i / 12 := by
  have a : 0 < 8*(1+q.C)*(q.δ d) := by cash [q.clip,q.δ_pos d]
  have b : 8*(1+q.C)*(q.δ d) ≤ q.D d / 12 := by
    cash [q.bank,q.clip,q.δ_pos d] unfold [Strip.D]
  cases i
  · rw [budget,Recipe.radius,q.scale d]
    constructor
    · cash [d.casts]
    · linear_combination (d.N:ℝ)*b
  · exact ⟨a,b⟩

end

namespace Cab
variable (F : Cab z) (G : Gear z.rankR)

local notation "dp" => F.dance G d q ε

/-- Marked goal in actual units. -/
abbrev target (ε : ℝˢ) (j : d.Run) :=
  F.mark d q (j.val+1) ε (q.slot ε) • F.ideal d q j ε

/-- Reference in scaled units. -/
def Ready (R : d.Reg → (obj).Flag) : Prop :=
  ∀ i, (R i).Fits deskScale ∧ (R i).nd ((dp).center i) ≺ 1

local notation "cst" => Ballet.cost (z.torque.body (q.slot ε) 0) ε G.m

def changeOne (i) (R T : (obj).Flag) :=
  cst T ((dp).post i) - cst R ((dp).ante i)

include p
variable [Passage]

theorem perform_direct (K) (k : (dp).Perform (body) G.m K)
    (R : d.Reg → (obj).Flag) (r : Ready d q F G R) :
    ∃ T : d.Reg → (obj).Flag,
      (∀ i, (T i).Nudged (R i) (std (budget q i))) ∧
      (∀ j, (T (some j)).nd ((target d q F ε j).scale ε⁻¹ (by trop only [p])) ≺ 1) ∧
      Capped (∑ i, changeOne d q F G i (R i) (T i)) (K * q.loss d) := by
  obtain ⟨B,n,g,c⟩ := k R (fun i => (r i).1.up (by trop only)) (fun i => (r i).2)
  refine ⟨B,n,fun j => ?_,c⟩
  let X := B (some j)
  let Y := (dp).goal j
  let Z := (target d q F ε j).scale ε⁻¹ (by trop only [p])
  have i : X.nd Y ≺ 1 := g j
  have e' : gR.Tiny (Y.nd Z).val := F.replay_goal d q j (by trop only [p]) G.ex
  change X.nd Z ≺ 1
  rtrop only [i,e',X.nd_triangle Y Z,X.nd_nonneg Z]

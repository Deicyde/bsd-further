/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Extract.Ultra

/-!
# Extending local operations by density
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)

lemma IsLocal.induction {K F : Type} [Field K] [Field F] [TopologicalSpace F] [ContinuousMul F]
    (ι : K →+* F) (hd : DenseRange ι) {E X Y : Type} {L : Layout E X} {M : Layout E Y}
    {A : Matrix Y X F} (ha : IsLocal L M A)
    {P : Matrix Y X F → Prop} (hc : IsClosed {B | P B})
    (h : ∀ B : Matrix Y X K, IsLocal L M B → P (B.map ι)) : P A := by
  obtain ⟨s, c, f, hf, he⟩ := ha
  let g (z : F → F) := Matrix.of fun y x => z c * ∏ i ∈ s, z (f i (y, x))
  have hg : Continuous g := by dsimp [g]; fun_prop
  rw [show A = g id by ext y x; exact he (y, x)]
  refine (DenseRange.piMap (fun _ : F => hd)).induction_on (p := fun z => P (g z))
    id (hc.preimage hg) fun a => ?_
  let B := Matrix.of fun y x => a c * ∏ i ∈ s, a (f i (y, x))
  change P (g (ι ∘ a))
  rw [show g (ι ∘ a) = B.map ι by ext; simp [g, B]]
  exact h B ⟨s, a c, fun i => a ∘ f i, fun i _ _ e => congrArg a (hf i _ _ e), fun _ => rfl⟩

end OAI.NumberTheory.HeckeWeil.T

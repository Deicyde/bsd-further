/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Feature

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

variable {S A K : Type} [Field K]

/-- Lift a WithBot price. -/
def costEmb (x : WithBot ℝ) : EReal := WithBot.recBotCoe ⊥ (fun r => (r : EReal)) x

/-- Restricting to matched support. -/
structure MatchFeatures [Zero A] (F G : Feature S A)
    {I : Type} (f : I → F.X) (g : I → G.X) : Prop where
  rel : ∀ a i j, F.v.rel a (f i) (f j) ↔ G.v.rel a (g i) (g j)
  fst : ∀ x, F.val x ≠ 0 → x ∈ Set.range f
  snd : ∀ x, G.val x ≠ 0 → x ∈ Set.range g
  val : ∀ i, F.val (f i) = G.val (g i)
  s : ∀ i, F.val (f i) ≠ 0 → F.s (f i) = G.s (g i)

end OAI.NumberTheory.HeckeWeil.Prism

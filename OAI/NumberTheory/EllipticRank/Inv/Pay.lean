/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Inv.Spacing
public import OAI.NumberTheory.EllipticRank.Inv.Palette

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette

open Lean.Parser.Tactic

/-- `pay [h,...]` is shorthand for `mcash only [P.s.grain,h,...]`,
unfolding `dust`, `fee`, `slack` and `disc`. Not gathering facts
from ambient locals unless `pay * ...`. The local variable `P` must be
named literally. -/
syntax (name := tacticPay) &"pay" optConfig (" *")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

macro_rules
  | `(tactic| pay $_c:optConfig $[*%$a]? $[[$hs,*]]? $[unfold [$us,*]]?) => do
    let ds := #[``Scale.dust, ``Scale.fee, ``Scale.slack, ``Scale.disc].map Lean.mkIdent
    let unfoldings := ds ++ (us.map (·.getElems)).getD #[]
    let p := Lean.mkIdent `P
    let hs := #[← `(Scale.grain (Palette.s $p))] ++ (hs.map (·.getElems)).getD #[]
    if a.isSome then
      `(tactic| mcash [$hs,*] unfold [$unfoldings,*])
    else
      `(tactic| mcash only [$hs,*] unfold [$unfoldings,*])

end OAI.NumberTheory.EllipticRank.Inv.Palette

/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Marker
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs

/-!
# Horizontal pencil, pullbacks and deck translations

API for marker pencil and substitutions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open LitMult Sheet CategoryTheory AG.Space

/-- Conditions on a pullback. -/
structure CanPull (A : HMat ℕ) (P : QMat ℕ ℕ) : Prop where
  integral : P.Integral True color color
  pd : ∃ s t, A.PD s ∧ (A.pull P).PD t ∧ s.card = t.card

/-- Marker API (including horizontal action API). -/
class MarkerAPI : Prop extends HorizontalAPI where
  marker_pd (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] (s) : (W.marker T s).PD s
  marker_isOne (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] : (W.marker T ∅).IsOne
  marker_product (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] {s t} :
    Disjoint s t → (W.marker T (s ∪ t)).Product (W.marker T s) (W.marker T t)
  eta_mark (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] {s A B x} :
    HMat.PD A s → HMat.PD B s → x ∈ T.H (B-A) →
    W.η.arr (W.mark T A B x) = W.act T.E A B (T.baseMult (B-A) x)
  hpull_comp (W : Coh) [W.Coords] (E : Curve) {A P Q} :
    CanPull A P → CanPull (A.pull P) Q →
    W.hpull E (A.pull P) Q ⊚ W.hpull E A P = W.hpull E A (P * Q)
  hpull_diagId (W : Coh) [W.Coords] (E : Curve) {s A} :
    HMat.PD A s → W.hpull E A (.diagId s) = (W.horiz E A).id
  hpull_act (W : Coh) [W.Coords] {E : Curve} {s t A B} {P : QMat ℕ ℕ} {m : LitMult E} :
    HMat.PD A s → HMat.PD B s → Adm (B-A) m →
    P.Integral True color color → s.card = t.card →
    (A.pull P).PD t → (B.pull P).PD t →
    W.η.arr (W.hpull E B P) ⊚ W.act E A B m =
      W.act E (A.pull P) (B.pull P) (LitMult.pull (B-A) P m) ⊚ W.η.arr (W.hpull E A P)
  hpull_mark (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge]
      {s t A B} {P : QMat ℕ ℕ} {x} :
    HMat.PD A s → HMat.PD B s → x ∈ T.H (B-A) →
    P.Integral True color color → s.card = t.card →
    (A.pull P).PD t → (B.pull P).PD t →
    W.hpull T.E B P ⊚ W.mark T A B x =
      W.mark T (A.pull P) (B.pull P) (T.pull P x) ⊚ W.hpull T.E A P
  deck_zero (W : Coh) [W.Coords] (E : Curve) {s A} :
    HMat.PD A s → W.deck E A 0 = (W.horiz E A).id
  deck_add (W : Coh) [W.Coords] (E : Curve) {s A} {t u : pt KB ⟶ E.world} :
    HMat.PD A s → IsOfFinAddOrder t → IsOfFinAddOrder u →
    W.deck E A (t+u) = W.deck E A t ⊚ W.deck E A u
  deck_iso (W : Coh) [W.Coords] (E : Curve) {s A} {t : pt KB ⟶ E.world} :
    HMat.PD A s → IsOfFinAddOrder t → (W.deck E A t).Iso
  deck_act (W : Coh) [W.Coords] {E : Curve} {s A B} {m : LitMult E} {t : pt KB ⟶ E.world} :
    HMat.PD A s → HMat.PD B s → Adm (B-A) m → IsOfFinAddOrder t →
    W.η.arr (W.deck E B t) ⊚ W.act E A B m =
      W.act E A B (LitMult.deck (B-A) t m) ⊚ W.η.arr (W.deck E A t)
  deck_mark (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge]
      {s A B x} {t : pt KB ⟶ T.E.world} :
    HMat.PD A s → HMat.PD B s → x ∈ T.H (B-A) → IsOfFinAddOrder t →
    W.deck T.E B t ⊚ W.mark T A B x = W.mark T A B x ⊚ W.deck T.E A t
  arr_mark {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
      (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] {s A B x} :
    HMat.PD A s → HMat.PD B s → x ∈ T.H (B-A) →
    F.c.arr (W.mark T A B x) = V.mark T A B x

export MarkerAPI (marker_pd marker_isOne marker_product eta_mark hpull_comp hpull_diagId
  hpull_act hpull_mark deck_zero deck_add deck_iso
  deck_act deck_mark)

namespace Map
export MarkerAPI (arr_mark)
end Map

end OAI.NumberTheory.BSD.RADCOM.Coh

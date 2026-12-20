/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Spill
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Light
public import OAI.NumberTheory.EllipticRank.Rebase.Mount

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

lemma masks : MaskPage z.press where
  emit_MM s p q x y a b c h :=
    z.spill_graph p s q a b x y c (flies_iff.mp h)

abbrev air : Air z.press where
  fly₂ := z.carry₂
  legal_fly₂ := by legal

lemma wind : AirPage z.air where
  aux_spec s p e n t m l g := by
    rw [Hom.image_le]
    exact z.aux s p e n t m l g
  fly₂_one s p := z.carry₂_one p s
  fly₂_add s p h k := z.carry₂_add p s (flies_iff.mp h) (flies_iff.mp k)
  fly₂_mul s p h k := z.carry₂_mul p s (flies_iff.mp h) (flies_iff.mp k)
  fly₂_mask s p := z.carry₂_mask p s
  pour_fly s p q a b h k := z.carry_drain p s q a b (flies_iff.mp h) (flies_iff.mp k)
  fly₂_ver s p := z.carry₂_ver p s
  emit₂_MM s p x y c h := z.spill_graph₂ p s x.width y.width c (flies_iff.mp h)

end Boat
end OAI.NumberTheory.RankCircuits.Square

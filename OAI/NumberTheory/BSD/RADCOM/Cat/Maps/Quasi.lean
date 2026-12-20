/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Lift
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TransLift
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reassociate

/-!
# Quasi-inverse

For F:C→D full faithful essentially surjective, construct `F.quasi`
Q:D→C and comparison isomorphisms FQ→id and QF→id. If F has partial
domain, Q takes values there and the second comparison is only on this
domain.

`quasi` is an abbreviation using `LiftData.lift`, thus inherits all
the usual instances for lift (in particular Total; IsEquiv under
F.Total, F.PP and F.Embeds; Sym under F.Sym).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.EssSurj]

def quasiData : D.idMap.LiftData F :=
  LiftData.ofExists fun X _ => EssSurj.ess_surj X

variable [F.Full] [F.Faithful]

abbrev quasi : D.Map C := F.quasiData.lift

instance : (F.comp F.quasi).Total := ⟨fun _ => by wt⟩

def quasiTarget : (F.comp F.quasi).Trans D.idMap := F.quasiData.compare

theorem isIso_quasiTarget : F.quasiTarget.IsIso :=
  F.quasiData.isIso_compare

private def rawSource :
    (F.comp (F.quasi.comp F)).Trans (F.comp C.idMap) where
  dom _ := by wt
  app X := F.quasiTarget.app (F.ob X)
  on _ := by wt
  natural' f _ _ := (F.quasiTarget.pre F).natural (by wt) (by wt)

private theorem rawIso : F.rawSource.IsIso :=
  fun X _ => F.isIso_quasiTarget _ (by wt)

@[no_expose] def quasiSource : (F.quasi.comp F).Trans C.idMap :=
  F.rawSource.lift (by intros; wt)

theorem isIso_quasiSource : F.quasiSource.IsIso :=
  F.rawIso.lift _

section
variable [F.PP] [F.Embeds]

theorem respects_quasiTarget : F.quasiTarget.Respects :=
  F.quasiData.respects_compare
private theorem rawRespects : F.rawSource.Respects :=
  fun X _ U u => (F.respects_quasiTarget.pre F) X (by wt) U u
theorem respects_quasiSource : F.quasiSource.Respects :=
  F.rawRespects.lift _
end

variable [C.Tensor] [D.Tensor] [F.Sym]

theorem monoidal_quasiTarget : F.quasiTarget.Monoidal :=
  F.quasiData.monoidal_compare

private theorem rawMonoidal : F.rawSource.Monoidal where
  unit := by
    have h := (F.monoidal_quasiTarget.pre F).unit
    rw [inclusion_comp_unit] at h
    rw [comp_inclusion_unit, ← assoc_unit]
    exact h
  split X Y _ _ := by
    have h := (F.monoidal_quasiTarget.pre F).split X Y (by wt) (by wt)
    rw [inclusion_comp_split] at h
    rwₒ [comp_inclusion_split, ← assoc_split]
    exact h

theorem monoidal_quasiSource : F.quasiSource.Monoidal :=
  F.rawMonoidal.lift _

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map

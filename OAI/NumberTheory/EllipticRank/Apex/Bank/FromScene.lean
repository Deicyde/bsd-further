/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Bank.API
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cellar
import OAI.NumberTheory.EllipticRank.Apex.Bank.Earn
import OAI.NumberTheory.EllipticRank.Apex.Burn.Hot

public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum
open Virtual Aero Aero.Inner

open OAI.NumberTheory.BSD.RADCOM

/-- Build costs with Bank arenas at every finite place. -/
theorem from_table [TPM.Buckets] {K : Type} [Field K] [NumberField K]
    {D : Rostrum.Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+} (T : TPM.Table B u) :
    ∃ C : Config.Costs D.S K, ∀ (p : Nat.Primes) (v : FinEmb K p),
      ∃ R : Arena C v, Bank R := by
  obtain ⟨C, agree⟩ := Rostrum.Winery.ordinary T
  refine ⟨C, fun p v => ?_⟩
  have hd : (fin v).Nominal := ⟨rfl,fun _ => rfl⟩
  let L := Row D.S (Cp p)
  let O : Pool C v :=
    ⟨TPM.Sample B u (.fin ⟨p,v⟩),fun s => (fin v).engine s.rep hd L,
      T.mean (.fin ⟨p,v⟩),fun c hc => agree ⟨p,v⟩ hd L c hc⟩
  exact ⟨_,pool_bank O (fun i => hydro (fin v) i.rep hd)⟩

end OAI.NumberTheory.EllipticRank.Apex

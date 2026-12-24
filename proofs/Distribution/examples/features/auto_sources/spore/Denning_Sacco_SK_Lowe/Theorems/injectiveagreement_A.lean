import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.Replay.injectiveagreement_A
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Denning_Sacco_Lowe_SK.injectiveagreement_A` of `examples/features/auto-sources/spore/Denning-Sacco-SK-Lowe.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.injectiveagreement_A.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Denning_Sacco_Lowe_SK.deep _root_.Denning_Sacco_Lowe_SK.injectiveagreement_A.deep :=
  Denning_Sacco_Lowe_SK.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.injectiveagreement_A.fails via Denning_Sacco_Lowe_SK.Replay.refutation

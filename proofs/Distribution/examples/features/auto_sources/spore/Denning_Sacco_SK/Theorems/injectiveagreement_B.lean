import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.Replay.injectiveagreement_B
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Denning_Sacco_SK.injectiveagreement_B` of `examples/features/auto-sources/spore/Denning-Sacco-SK.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.injectiveagreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Denning_Sacco_SK.deep _root_.Denning_Sacco_SK.injectiveagreement_B.deep :=
  Denning_Sacco_SK.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.injectiveagreement_B.fails via Denning_Sacco_SK.Replay.refutation

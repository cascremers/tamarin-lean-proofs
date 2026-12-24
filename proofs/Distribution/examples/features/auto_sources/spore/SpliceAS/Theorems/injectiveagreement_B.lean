import Distribution.examples.features.auto_sources.spore.SpliceAS.Replay.injectiveagreement_B
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS.injectiveagreement_B` of `examples/features/auto-sources/spore/SpliceAS.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.injectiveagreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS.deep _root_.SpliceAS.injectiveagreement_B.deep :=
  SpliceAS.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.injectiveagreement_B.fails via SpliceAS.Replay.refutation

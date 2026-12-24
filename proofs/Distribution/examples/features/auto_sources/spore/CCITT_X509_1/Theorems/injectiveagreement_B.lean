import Distribution.examples.features.auto_sources.spore.CCITT_X509_1.Replay.injectiveagreement_B
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CcittX509_1.injectiveagreement_B` of `examples/features/auto-sources/spore/CCITT_X509_1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1.injectiveagreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CcittX509_1.deep _root_.CcittX509_1.injectiveagreement_B.deep :=
  CcittX509_1.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1.injectiveagreement_B.fails via CcittX509_1.Replay.refutation

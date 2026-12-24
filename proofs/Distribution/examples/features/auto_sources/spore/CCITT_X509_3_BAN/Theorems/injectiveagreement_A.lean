import Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.Replay.injectiveagreement_A
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CcittX509_3_BAN.injectiveagreement_A` of `examples/features/auto-sources/spore/CCITT_X509_3_BAN.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.injectiveagreement_A.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CcittX509_3_BAN.deep _root_.CcittX509_3_BAN.injectiveagreement_A.deep :=
  CcittX509_3_BAN.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.injectiveagreement_A.fails via CcittX509_3_BAN.Replay.refutation

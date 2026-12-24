import Distribution.examples.features.configuration.configuration.Replay.test_lemma
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TestConfiguration.test_lemma` of `examples/features/configuration/configuration.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.configuration.configuration.test_lemma.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TestConfiguration.deep _root_.TestConfiguration.test_lemma.deep :=
  TestConfiguration.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.configuration.configuration.test_lemma.holds via TestConfiguration.Replay.proof

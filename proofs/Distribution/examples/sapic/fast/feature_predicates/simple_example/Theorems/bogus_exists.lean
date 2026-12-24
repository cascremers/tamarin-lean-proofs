import Distribution.examples.sapic.fast.feature_predicates.simple_example.Replay.bogus_exists
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SimpleIf.bogus_exists` of `examples/sapic/fast/feature-predicates/simple_example.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.simple_example.bogus_exists.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SimpleIf.deep _root_.SimpleIf.bogus_exists.deep :=
  SimpleIf.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.simple_example.bogus_exists.holds via SimpleIf.Replay.proof

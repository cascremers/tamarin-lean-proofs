import Distribution.examples.sapic.fast.feature_predicates.binding.Replay.C_exists
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PredicatesBinding.C_exists` of `examples/sapic/fast/feature-predicates/binding.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.binding.C_exists.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PredicatesBinding.deep _root_.PredicatesBinding.C_exists.deep :=
  PredicatesBinding.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.binding.C_exists.holds via PredicatesBinding.Replay.proof

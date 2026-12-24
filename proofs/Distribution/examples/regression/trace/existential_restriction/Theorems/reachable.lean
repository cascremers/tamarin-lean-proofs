import Distribution.examples.regression.trace.existential_restriction.Replay.reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ExistentialRestriction.reachable` of `examples/regression/trace/existential-restriction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.existential_restriction.reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ExistentialRestriction.deep _root_.ExistentialRestriction.reachable.deep :=
  ExistentialRestriction.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.existential_restriction.reachable.holds via ExistentialRestriction.Replay.proof

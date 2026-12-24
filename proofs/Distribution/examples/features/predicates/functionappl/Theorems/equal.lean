import Distribution.examples.features.predicates.functionappl.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `minimal_predicates.equal` of `examples/features/predicates/functionappl.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.predicates.functionappl.equal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.minimal_predicates.deep _root_.minimal_predicates.equal.deep :=
  minimal_predicates.Replay.At2.Claim1.equal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.predicates.functionappl.equal.holds via minimal_predicates.Replay.At2.Claim1.equal_proof

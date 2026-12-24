import Distribution.examples.features.predicates.functionappl.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `minimal_predicates.one_smaller_two` of `examples/features/predicates/functionappl.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.predicates.functionappl.one_smaller_two.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.minimal_predicates.deep _root_.minimal_predicates.one_smaller_two.deep :=
  minimal_predicates.one_smaller_two_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.predicates.functionappl.one_smaller_two.holds via minimal_predicates.one_smaller_two_proof

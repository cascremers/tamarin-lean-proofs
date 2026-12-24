import Distribution.examples.features.predicates.functionappl.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `minimal_predicates.unequal` of `examples/features/predicates/functionappl.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.predicates.functionappl.unequal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.minimal_predicates.deep _root_.minimal_predicates.unequal.deep :=
  minimal_predicates.unequal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.predicates.functionappl.unequal.holds via minimal_predicates.unequal_proof

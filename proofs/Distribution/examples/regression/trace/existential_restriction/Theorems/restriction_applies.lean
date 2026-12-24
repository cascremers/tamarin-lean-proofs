import Distribution.examples.regression.trace.existential_restriction.Proofs
import Distribution.examples.regression.trace.existential_restriction.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ExistentialRestriction.restriction_applies` of `examples/regression/trace/existential-restriction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.existential_restriction.restriction_applies.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ExistentialRestriction.deep _root_.ExistentialRestriction.restriction_applies.deep :=
  ExistentialRestriction.restriction_applies.semantics_iff.2 ExistentialRestriction.restriction_applies_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.existential_restriction.restriction_applies.holds via ExistentialRestriction.restriction_applies_proof

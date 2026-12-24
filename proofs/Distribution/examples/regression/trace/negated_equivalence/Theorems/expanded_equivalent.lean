import Distribution.examples.regression.trace.negated_equivalence.Proofs
import Distribution.examples.regression.trace.negated_equivalence.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NegatedEquivalence.expanded_equivalent` of `examples/regression/trace/negated-equivalence.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.negated_equivalence.expanded_equivalent.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NegatedEquivalence.deep _root_.NegatedEquivalence.expanded_equivalent.deep :=
  NegatedEquivalence.expanded_equivalent.semantics_iff.2 NegatedEquivalence.expanded_equivalent_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.negated_equivalence.expanded_equivalent.holds via NegatedEquivalence.expanded_equivalent_proof

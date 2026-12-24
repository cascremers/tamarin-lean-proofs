import Distribution.examples.regression.trace.negated_equivalence.Proofs
import Distribution.examples.regression.trace.negated_equivalence.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NegatedEquivalence.negated_equivalence` of `examples/regression/trace/negated-equivalence.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.negated_equivalence.negated_equivalence.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NegatedEquivalence.deep _root_.NegatedEquivalence.negated_equivalence.deep :=
  NegatedEquivalence.negated_equivalence.semantics_iff.2 NegatedEquivalence.negated_equivalence_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.negated_equivalence.negated_equivalence.holds via NegatedEquivalence.negated_equivalence_proof

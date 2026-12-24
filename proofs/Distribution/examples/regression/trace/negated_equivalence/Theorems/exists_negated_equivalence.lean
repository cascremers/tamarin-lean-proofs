import Distribution.examples.regression.trace.negated_equivalence.Replay.exists_negated_equivalence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NegatedEquivalence.exists_negated_equivalence` of `examples/regression/trace/negated-equivalence.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.negated_equivalence.exists_negated_equivalence.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NegatedEquivalence.deep _root_.NegatedEquivalence.exists_negated_equivalence.deep :=
  NegatedEquivalence.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.negated_equivalence.exists_negated_equivalence.holds via NegatedEquivalence.Replay.proof

import Distribution.examples.regression.trace.nat_subterm_sorts.Proofs
import Distribution.examples.regression.trace.nat_subterm_sorts.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NatSubtermSorts.restricted_equality` of `examples/regression/trace/nat-subterm-sorts.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.restricted_equality.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NatSubtermSorts.deep _root_.NatSubtermSorts.restricted_equality.deep :=
  NatSubtermSorts.restricted_equality.semantics_iff.2 NatSubtermSorts.restricted_equality_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.restricted_equality.holds via NatSubtermSorts.restricted_equality_proof

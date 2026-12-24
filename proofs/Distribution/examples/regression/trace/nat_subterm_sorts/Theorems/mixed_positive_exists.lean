import Distribution.examples.regression.trace.nat_subterm_sorts.Proofs
import Distribution.examples.regression.trace.nat_subterm_sorts.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NatSubtermSorts.mixed_positive_exists` of `examples/regression/trace/nat-subterm-sorts.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.mixed_positive_exists.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NatSubtermSorts.deep _root_.NatSubtermSorts.mixed_positive_exists.deep :=
  NatSubtermSorts.mixed_positive_exists.semantics_iff.2 NatSubtermSorts.mixed_positive_exists_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.mixed_positive_exists.holds via NatSubtermSorts.mixed_positive_exists_proof

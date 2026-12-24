import Distribution.examples.regression.trace.nat_subterm_sorts.Proofs
import Distribution.examples.regression.trace.nat_subterm_sorts.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NatSubtermSorts.restricted_subterm` of `examples/regression/trace/nat-subterm-sorts.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.restricted_subterm.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NatSubtermSorts.deep _root_.NatSubtermSorts.restricted_subterm.deep :=
  NatSubtermSorts.restricted_subterm.semantics_iff.2 NatSubtermSorts.restricted_subterm_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.restricted_subterm.holds via NatSubtermSorts.restricted_subterm_proof

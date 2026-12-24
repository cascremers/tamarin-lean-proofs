import Distribution.examples.regression.trace.nat_subterm_sorts.Proofs
import Distribution.examples.regression.trace.nat_subterm_sorts.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NatSubtermSorts.typed_total_order` of `examples/regression/trace/nat-subterm-sorts.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.typed_total_order.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NatSubtermSorts.deep _root_.NatSubtermSorts.typed_total_order.deep :=
  NatSubtermSorts.typed_total_order.semantics_iff.2 NatSubtermSorts.typed_total_order_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.typed_total_order.holds via NatSubtermSorts.typed_total_order_proof

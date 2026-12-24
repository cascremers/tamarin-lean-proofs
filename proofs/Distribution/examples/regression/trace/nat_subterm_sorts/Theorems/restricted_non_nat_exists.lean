import Distribution.examples.regression.trace.nat_subterm_sorts.Replay.restricted_non_nat_exists
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NatSubtermSorts.restricted_non_nat_exists` of `examples/regression/trace/nat-subterm-sorts.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.restricted_non_nat_exists.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NatSubtermSorts.deep _root_.NatSubtermSorts.restricted_non_nat_exists.deep :=
  NatSubtermSorts.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.restricted_non_nat_exists.holds via NatSubtermSorts.Replay.proof

import Distribution.examples.regression.trace.nat_subterm_sorts.Replay.hash_event_exists
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NatSubtermSorts.hash_event_exists` of `examples/regression/trace/nat-subterm-sorts.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.hash_event_exists.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NatSubtermSorts.deep _root_.NatSubtermSorts.hash_event_exists.deep :=
  NatSubtermSorts.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.hash_event_exists.holds via NatSubtermSorts.Replay.proof

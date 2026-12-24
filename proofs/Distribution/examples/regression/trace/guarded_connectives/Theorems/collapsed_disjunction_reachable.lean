import Distribution.examples.regression.trace.guarded_connectives.Replay.collapsed_disjunction_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GuardedConnectives.collapsed_disjunction_reachable` of `examples/regression/trace/guarded-connectives.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.collapsed_disjunction_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GuardedConnectives.deep _root_.GuardedConnectives.collapsed_disjunction_reachable.deep :=
  GuardedConnectives.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.collapsed_disjunction_reachable.holds via GuardedConnectives.Replay.proof

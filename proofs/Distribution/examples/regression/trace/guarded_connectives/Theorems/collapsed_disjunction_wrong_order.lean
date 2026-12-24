import Distribution.examples.regression.trace.guarded_connectives.Proofs
import Distribution.examples.regression.trace.guarded_connectives.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GuardedConnectives.collapsed_disjunction_wrong_order` of `examples/regression/trace/guarded-connectives.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.collapsed_disjunction_wrong_order.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GuardedConnectives.deep _root_.GuardedConnectives.collapsed_disjunction_wrong_order.deep :=
  fun h => GuardedConnectives.collapsed_disjunction_wrong_order_proof (GuardedConnectives.collapsed_disjunction_wrong_order.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.collapsed_disjunction_wrong_order.fails via GuardedConnectives.collapsed_disjunction_wrong_order_proof

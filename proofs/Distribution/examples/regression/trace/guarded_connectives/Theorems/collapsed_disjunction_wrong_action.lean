import Distribution.examples.regression.trace.guarded_connectives.Proofs
import Distribution.examples.regression.trace.guarded_connectives.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GuardedConnectives.collapsed_disjunction_wrong_action` of `examples/regression/trace/guarded-connectives.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.collapsed_disjunction_wrong_action.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GuardedConnectives.deep _root_.GuardedConnectives.collapsed_disjunction_wrong_action.deep :=
  fun h => GuardedConnectives.collapsed_disjunction_wrong_action_proof (GuardedConnectives.collapsed_disjunction_wrong_action.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.collapsed_disjunction_wrong_action.fails via GuardedConnectives.collapsed_disjunction_wrong_action_proof

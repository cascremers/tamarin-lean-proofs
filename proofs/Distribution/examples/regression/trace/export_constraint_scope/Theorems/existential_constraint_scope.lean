import Distribution.examples.regression.trace.export_constraint_scope.Proofs
import Distribution.examples.regression.trace.export_constraint_scope.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `export_constraint_scope.existential_constraint_scope` of `examples/regression/trace/export-constraint-scope.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.export_constraint_scope.existential_constraint_scope.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.export_constraint_scope.deep _root_.export_constraint_scope.existential_constraint_scope.deep :=
  export_constraint_scope.existential_constraint_scope.semantics_iff.2 export_constraint_scope.existential_constraint_scope_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.export_constraint_scope.existential_constraint_scope.holds via export_constraint_scope.existential_constraint_scope_proof

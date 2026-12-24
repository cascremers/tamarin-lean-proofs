import Distribution.examples.regression.trace.partial_evaluation_export.Replay.first_specialization_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PartialEvaluationExport.first_specialization_reachable` of `examples/regression/trace/partial-evaluation-export.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.first_specialization_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PartialEvaluationExport.deep _root_.PartialEvaluationExport.first_specialization_reachable.deep :=
  PartialEvaluationExport.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.first_specialization_reachable.holds via PartialEvaluationExport.Replay.proof

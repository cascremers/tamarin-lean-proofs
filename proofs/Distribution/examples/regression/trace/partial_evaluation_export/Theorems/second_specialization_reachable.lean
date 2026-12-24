import Distribution.examples.regression.trace.partial_evaluation_export.Replay.second_specialization_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PartialEvaluationExport.second_specialization_reachable` of `examples/regression/trace/partial-evaluation-export.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.second_specialization_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PartialEvaluationExport.deep _root_.PartialEvaluationExport.second_specialization_reachable.deep :=
  PartialEvaluationExport.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.second_specialization_reachable.holds via PartialEvaluationExport.Replay.proof

import Distribution.examples.regression.trace.partial_evaluation_export.Replay.embedded_restriction_repeated
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PartialEvaluationExport.embedded_restriction_repeated` of `examples/regression/trace/partial-evaluation-export.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.embedded_restriction_repeated.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PartialEvaluationExport.deep _root_.PartialEvaluationExport.embedded_restriction_repeated.deep :=
  PartialEvaluationExport.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.embedded_restriction_repeated.holds via PartialEvaluationExport.Replay.proof

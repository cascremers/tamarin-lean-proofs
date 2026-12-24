import Distribution.examples.regression.trace.partial_evaluation_export.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PartialEvaluationExport.embedded_restriction_second` of `examples/regression/trace/partial-evaluation-export.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.embedded_restriction_second.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PartialEvaluationExport.deep _root_.PartialEvaluationExport.embedded_restriction_second.deep :=
  PartialEvaluationExport.Replay.embedded_restriction_second_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.embedded_restriction_second.fails via PartialEvaluationExport.Replay.embedded_restriction_second_refutation

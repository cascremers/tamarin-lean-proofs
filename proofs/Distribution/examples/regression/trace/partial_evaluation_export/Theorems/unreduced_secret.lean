import Distribution.examples.regression.trace.partial_evaluation_export.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PartialEvaluationExport.unreduced_secret` of `examples/regression/trace/partial-evaluation-export.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.unreduced_secret.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PartialEvaluationExport.deep _root_.PartialEvaluationExport.unreduced_secret.deep :=
  PartialEvaluationExport.Replay.unreduced_secret_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.unreduced_secret.fails via PartialEvaluationExport.Replay.unreduced_secret_refutation

import Distribution.examples.regression.trace.partial_evaluation_export.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PartialEvaluationExport.pruned_family_unreachable` of `examples/regression/trace/partial-evaluation-export.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.pruned_family_unreachable.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PartialEvaluationExport.deep _root_.PartialEvaluationExport.pruned_family_unreachable.deep :=
  PartialEvaluationExport.Replay.pruned_family_unreachable_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_export.pruned_family_unreachable.fails via PartialEvaluationExport.Replay.pruned_family_unreachable_refutation

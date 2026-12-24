import Distribution.examples.regression.trace.partial_evaluation_collision.Replay.false_safety
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PartialEvaluationCollision.false_safety` of `examples/regression/trace/partial-evaluation-collision.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_collision.false_safety.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PartialEvaluationCollision.deep _root_.PartialEvaluationCollision.false_safety.deep :=
  PartialEvaluationCollision.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_collision.false_safety.fails via PartialEvaluationCollision.Replay.refutation

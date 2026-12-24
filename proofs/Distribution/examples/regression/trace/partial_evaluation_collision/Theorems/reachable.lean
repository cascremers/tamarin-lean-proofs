import Distribution.examples.regression.trace.partial_evaluation_collision.Replay.reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PartialEvaluationCollision.reachable` of `examples/regression/trace/partial-evaluation-collision.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_collision.reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PartialEvaluationCollision.deep _root_.PartialEvaluationCollision.reachable.deep :=
  PartialEvaluationCollision.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_collision.reachable.holds via PartialEvaluationCollision.Replay.proof

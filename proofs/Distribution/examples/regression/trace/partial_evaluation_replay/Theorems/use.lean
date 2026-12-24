import Distribution.examples.regression.trace.partial_evaluation_replay.Replay.use
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PartialEvaluationReplay.use` of `examples/regression/trace/partial-evaluation-replay.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_replay.use.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PartialEvaluationReplay.deep _root_.PartialEvaluationReplay.use.deep :=
  PartialEvaluationReplay.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.partial_evaluation_replay.use.holds via PartialEvaluationReplay.Replay.proof

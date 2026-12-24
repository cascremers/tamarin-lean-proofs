import Distribution.examples.loops.Minimal_Loop_Example.Replay.Satisfied_by_empty_trace_only
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Minimal_Loop_Example.Satisfied_by_empty_trace_only` of `examples/loops/Minimal_Loop_Example.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Minimal_Loop_Example.Satisfied_by_empty_trace_only.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Minimal_Loop_Example.deep _root_.Minimal_Loop_Example.Satisfied_by_empty_trace_only.deep :=
  Minimal_Loop_Example.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Minimal_Loop_Example.Satisfied_by_empty_trace_only.holds via Minimal_Loop_Example.Replay.proof

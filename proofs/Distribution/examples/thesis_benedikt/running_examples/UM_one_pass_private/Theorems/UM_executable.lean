import Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_private.Replay.UM_executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_one_pass_private.UM_executable` of `examples/thesis-benedikt/running-examples/UM_one_pass_private.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_private.UM_executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_one_pass_private.deep _root_.UM_one_pass_private.UM_executable.deep :=
  UM_one_pass_private.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_private.UM_executable.holds via UM_one_pass_private.Replay.proof

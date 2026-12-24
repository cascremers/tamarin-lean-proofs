import Distribution.examples.features.xor.CH07.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CH07.executable` of `examples/features/xor/CH07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.CH07.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.executable.deep :=
  CH07.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.CH07.executable.holds via CH07.Replay.proof

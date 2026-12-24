import Distribution.examples.features.xor.KCL07.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KCL07.executable` of `examples/features/xor/KCL07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.KCL07.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KCL07.deep _root_.KCL07.executable.deep :=
  KCL07.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.KCL07.executable.holds via KCL07.Replay.proof

import Distribution.examples.features.xor.obsolete.KCL07_manualproof.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KCL07.executable` of `examples/features/xor/obsolete/KCL07-manualproof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.obsolete.KCL07_manualproof.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KCL07.deep _root_.KCL07.executable.deep :=
  KCL07.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.obsolete.KCL07_manualproof.executable.holds via KCL07.Replay.proof

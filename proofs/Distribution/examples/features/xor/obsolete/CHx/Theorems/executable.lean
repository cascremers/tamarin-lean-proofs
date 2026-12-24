import Distribution.examples.features.xor.obsolete.CHx.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CHx.executable` of `examples/features/xor/obsolete/CHx.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.obsolete.CHx.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CHx.deep _root_.CHx.executable.deep :=
  CHx.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.obsolete.CHx.executable.holds via CHx.Replay.proof

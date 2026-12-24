import Distribution.examples.features.xor.OTYT06.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.executable` of `examples/features/xor/OTYT06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.OTYT06.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.executable.deep :=
  OTYT06.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.OTYT06.executable.holds via OTYT06.Replay.proof

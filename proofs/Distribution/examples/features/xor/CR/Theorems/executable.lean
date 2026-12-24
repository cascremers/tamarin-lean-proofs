import Distribution.examples.features.xor.CR.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CR.executable` of `examples/features/xor/CR.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.CR.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CR.deep _root_.CR.executable.deep :=
  CR.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.CR.executable.holds via CR.Replay.proof

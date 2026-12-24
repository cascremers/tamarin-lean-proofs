import Distribution.examples.sapic.fast.feature_xor.CRxor.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CRXOR.executable` of `examples/sapic/fast/feature-xor/CRxor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CRxor.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.executable.deep :=
  CRXOR.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CRxor.executable.holds via CRXOR.Replay.proof

import Distribution.examples.loops.TESLA_Scheme2_lossless.Replay.honestly_executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TESLA_Scheme2_lossless.honestly_executable` of `examples/loops/TESLA_Scheme2_lossless.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.TESLA_Scheme2_lossless.honestly_executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TESLA_Scheme2_lossless.deep _root_.TESLA_Scheme2_lossless.honestly_executable.deep :=
  TESLA_Scheme2_lossless.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.TESLA_Scheme2_lossless.honestly_executable.holds via TESLA_Scheme2_lossless.Replay.proof

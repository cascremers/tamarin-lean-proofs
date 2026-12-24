import Distribution.examples.loops.TESLA_Scheme2_lossless.TeslaLosslessAuthenticationProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TESLA_Scheme2_lossless.authentic` of `examples/loops/TESLA_Scheme2_lossless.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.TESLA_Scheme2_lossless.authentic.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TESLA_Scheme2_lossless.deep _root_.TESLA_Scheme2_lossless.authentic.deep :=
  TESLA_Scheme2_lossless.authentic_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.TESLA_Scheme2_lossless.authentic.holds via TESLA_Scheme2_lossless.authentic_proof

import Distribution.examples.loops.TESLA_Scheme2.TeslaFullAuthenticationProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TESLA_Scheme2.authentic` of `examples/loops/TESLA_Scheme2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.TESLA_Scheme2.authentic.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TESLA_Scheme2.deep _root_.TESLA_Scheme2.authentic.deep :=
  TESLA_Scheme2.authentic_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.TESLA_Scheme2.authentic.holds via TESLA_Scheme2.authentic_proof

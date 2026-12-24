import Distribution.examples.loops.TESLA_Scheme1.Proofs
import Distribution.examples.loops.TESLA_Scheme1.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TESLA_Scheme1.authentic` of `examples/loops/TESLA_Scheme1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.TESLA_Scheme1.authentic.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TESLA_Scheme1.deep _root_.TESLA_Scheme1.authentic.deep :=
  TESLA_Scheme1.authentic.semantics_iff.2 TESLA_Scheme1.authentic_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.TESLA_Scheme1.authentic.holds via TESLA_Scheme1.authentic_proof

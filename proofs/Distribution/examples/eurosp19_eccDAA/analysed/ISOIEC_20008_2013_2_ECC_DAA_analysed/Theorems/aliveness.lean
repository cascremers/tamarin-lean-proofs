import Distribution.examples.eurosp19_eccDAA.analysed.ISOIEC_20008_2013_2_ECC_DAA_analysed.Daa2EccPrintedProofs
import Distribution.examples.eurosp19_eccDAA.analysed.ISOIEC_20008_2013_2_ECC_DAA_analysed.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISOIEC_20008_2013_2_ECC_DAA.aliveness` of `examples/eurosp19-eccDAA/analysed/ISOIEC_20008_2013_2_ECC_DAA.analysed.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.eurosp19_eccDAA.analysed.ISOIEC_20008_2013_2_ECC_DAA_analysed.aliveness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISOIEC_20008_2013_2_ECC_DAA.deep _root_.ISOIEC_20008_2013_2_ECC_DAA.aliveness.deep :=
  ISOIEC_20008_2013_2_ECC_DAA.aliveness.semantics_iff.2 ISOIEC_20008_2013_2_ECC_DAA.Auth.aliveness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.eurosp19_eccDAA.analysed.ISOIEC_20008_2013_2_ECC_DAA_analysed.aliveness.holds via ISOIEC_20008_2013_2_ECC_DAA.Auth.aliveness_proof

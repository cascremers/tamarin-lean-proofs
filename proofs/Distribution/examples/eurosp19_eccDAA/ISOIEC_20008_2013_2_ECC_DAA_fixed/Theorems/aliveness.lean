import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_fixed.Daa2EccFixedProofs
import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_fixed.Correspondence.DaaEccFixed
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISOIEC_20008_2013_2_ECC_DAA_FIXED.aliveness` of `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.fixed.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_fixed.aliveness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISOIEC_20008_2013_2_ECC_DAA_FIXED.deep _root_.ISOIEC_20008_2013_2_ECC_DAA_FIXED.aliveness.deep :=
  ISOIEC_20008_2013_2_ECC_DAA_FIXED.aliveness.semantics_iff.2 ISOIEC_20008_2013_2_ECC_DAA_FIXED.Auth.aliveness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_fixed.aliveness.holds via ISOIEC_20008_2013_2_ECC_DAA_FIXED.Auth.aliveness_proof

import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.Daa2EccProofs
import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.Correspondence.DaaEcc
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISOIEC_20008_2013_2_ECC_DAA.aliveness` of `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.aliveness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISOIEC_20008_2013_2_ECC_DAA.deep _root_.ISOIEC_20008_2013_2_ECC_DAA.aliveness.deep :=
  ISOIEC_20008_2013_2_ECC_DAA.aliveness.semantics_iff.2 ISOIEC_20008_2013_2_ECC_DAA.Auth.aliveness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.aliveness.holds via ISOIEC_20008_2013_2_ECC_DAA.Auth.aliveness_proof

import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_fixed.Replay.functional_correctness
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISOIEC_20008_2013_2_ECC_DAA_FIXED.functional_correctness` of `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.fixed.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_fixed.functional_correctness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISOIEC_20008_2013_2_ECC_DAA_FIXED.deep _root_.ISOIEC_20008_2013_2_ECC_DAA_FIXED.functional_correctness.deep :=
  ISOIEC_20008_2013_2_ECC_DAA_FIXED.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_fixed.functional_correctness.holds via ISOIEC_20008_2013_2_ECC_DAA_FIXED.Replay.proof

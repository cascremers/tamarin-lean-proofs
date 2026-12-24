import Distribution.examples.eurosp19_eccDAA.analysed.ISOIEC_20008_2013_2_ECC_DAA_analysed.Replay.can_be_deanonymised
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISOIEC_20008_2013_2_ECC_DAA.can_be_deanonymised` of `examples/eurosp19-eccDAA/analysed/ISOIEC_20008_2013_2_ECC_DAA.analysed.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.eurosp19_eccDAA.analysed.ISOIEC_20008_2013_2_ECC_DAA_analysed.can_be_deanonymised.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISOIEC_20008_2013_2_ECC_DAA.deep _root_.ISOIEC_20008_2013_2_ECC_DAA.can_be_deanonymised.deep :=
  ISOIEC_20008_2013_2_ECC_DAA.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.eurosp19_eccDAA.analysed.ISOIEC_20008_2013_2_ECC_DAA_analysed.can_be_deanonymised.holds via ISOIEC_20008_2013_2_ECC_DAA.Replay.proof

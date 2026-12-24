import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.Replay.secrecy_cre
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISOIEC_20008_2013_2_ECC_DAA.secrecy_cre` of `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.secrecy_cre.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISOIEC_20008_2013_2_ECC_DAA.deep _root_.ISOIEC_20008_2013_2_ECC_DAA.secrecy_cre.deep :=
  ISOIEC_20008_2013_2_ECC_DAA.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.secrecy_cre.fails via ISOIEC_20008_2013_2_ECC_DAA.Replay.refutation

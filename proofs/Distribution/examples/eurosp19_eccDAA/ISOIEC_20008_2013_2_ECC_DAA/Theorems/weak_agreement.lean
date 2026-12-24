import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.Replay.weak_agreement
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISOIEC_20008_2013_2_ECC_DAA.weak_agreement` of `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.weak_agreement.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISOIEC_20008_2013_2_ECC_DAA.deep _root_.ISOIEC_20008_2013_2_ECC_DAA.weak_agreement.deep :=
  ISOIEC_20008_2013_2_ECC_DAA.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA.weak_agreement.fails via ISOIEC_20008_2013_2_ECC_DAA.Replay.refutation

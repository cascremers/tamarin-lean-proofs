import Distribution.examples.csf23_subterms.YellowTest.BeyondYellowTestProofs
import Distribution.examples.csf23_subterms.YellowTest.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YellowTest.YellowGreen` of `examples/csf23-subterms/YellowTest.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.YellowTest.YellowGreen.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YellowTest.deep _root_.YellowTest.YellowGreen.deep :=
  fun h => YellowTest.YellowGreen_proof (YellowTest.YellowGreen.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.YellowTest.YellowGreen.fails via YellowTest.YellowGreen_proof

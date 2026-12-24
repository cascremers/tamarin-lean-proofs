import Distribution.examples.csf23_subterms.YellowTest.Csf23YellowTestProofs
import Distribution.examples.csf23_subterms.YellowTest.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YellowTest.RedYellow` of `examples/csf23-subterms/YellowTest.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.YellowTest.RedYellow.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YellowTest.deep _root_.YellowTest.RedYellow.deep :=
  fun h => YellowTest.RedYellow_proof (YellowTest.RedYellow.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.YellowTest.RedYellow.fails via YellowTest.RedYellow_proof

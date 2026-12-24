import Distribution.examples.csf23_subterms.YellowTest.Csf23YellowTestProofs
import Distribution.examples.csf23_subterms.YellowTest.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YellowTest.GreenYellow` of `examples/csf23-subterms/YellowTest.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.YellowTest.GreenYellow.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YellowTest.deep _root_.YellowTest.GreenYellow.deep :=
  YellowTest.GreenYellow.semantics_iff.2 YellowTest.GreenYellow_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.YellowTest.GreenYellow.holds via YellowTest.GreenYellow_proof

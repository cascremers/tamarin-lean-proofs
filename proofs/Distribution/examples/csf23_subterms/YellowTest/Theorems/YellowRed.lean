import Distribution.examples.csf23_subterms.YellowTest.BeyondYellowTestProofs
import Distribution.examples.csf23_subterms.YellowTest.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YellowTest.YellowRed` of `examples/csf23-subterms/YellowTest.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.YellowTest.YellowRed.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YellowTest.deep _root_.YellowTest.YellowRed.deep :=
  YellowTest.YellowRed.semantics_iff.2 YellowTest.YellowRed_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.YellowTest.YellowRed.holds via YellowTest.YellowRed_proof

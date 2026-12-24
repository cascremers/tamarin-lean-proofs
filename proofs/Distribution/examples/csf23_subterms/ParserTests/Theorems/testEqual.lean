import Distribution.examples.csf23_subterms.ParserTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ParserTests.testEqual` of `examples/csf23-subterms/ParserTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.testEqual.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ParserTests.deep _root_.ParserTests.testEqual.deep :=
  ParserTests.Model.self_subterm
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.testEqual.holds via ParserTests.Model.self_subterm

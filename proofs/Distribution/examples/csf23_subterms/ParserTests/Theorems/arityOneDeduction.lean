import Distribution.examples.csf23_subterms.ParserTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ParserTests.arityOneDeduction` of `examples/csf23-subterms/ParserTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.arityOneDeduction.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ParserTests.deep _root_.ParserTests.arityOneDeduction.deep :=
  ParserTests.Model.hash_below
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.arityOneDeduction.holds via ParserTests.Model.hash_below

import Distribution.examples.csf23_subterms.ParserTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ParserTests.Sneg` of `examples/csf23-subterms/ParserTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.Sneg.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ParserTests.deep _root_.ParserTests.Sneg.deep :=
  ParserTests.Model.pair_chain
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.Sneg.holds via ParserTests.Model.pair_chain

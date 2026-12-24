import Distribution.examples.csf23_subterms.ParserTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ParserTests.Sinvalid` of `examples/csf23-subterms/ParserTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.Sinvalid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ParserTests.deep _root_.ParserTests.Sinvalid.deep :=
  ParserTests.Model.public_atom
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.Sinvalid.holds via ParserTests.Model.public_atom

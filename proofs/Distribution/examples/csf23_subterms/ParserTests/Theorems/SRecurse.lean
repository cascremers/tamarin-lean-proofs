import Distribution.examples.csf23_subterms.ParserTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ParserTests.SRecurse` of `examples/csf23-subterms/ParserTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.SRecurse.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ParserTests.deep _root_.ParserTests.SRecurse.deep :=
  ParserTests.Model.no_larger_pair
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.SRecurse.holds via ParserTests.Model.no_larger_pair

import Distribution.examples.csf23_subterms.ParserTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ParserTests.SACRecurse` of `examples/csf23-subterms/ParserTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.SACRecurse.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ParserTests.deep _root_.ParserTests.SACRecurse.deep :=
  ParserTests.Model.no_larger_bag
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.SACRecurse.holds via ParserTests.Model.no_larger_bag

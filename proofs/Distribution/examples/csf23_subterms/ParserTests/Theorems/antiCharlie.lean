import Distribution.examples.csf23_subterms.ParserTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ParserTests.antiCharlie` of `examples/csf23-subterms/ParserTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.antiCharlie.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ParserTests.deep _root_.ParserTests.antiCharlie.deep :=
  ParserTests.Model.nat_antisymm
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.ParserTests.antiCharlie.holds via ParserTests.Model.nat_antisymm

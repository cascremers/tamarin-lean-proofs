import Distribution.examples.csf23_subterms.FreshOrderingTest.Proofs
import Distribution.examples.csf23_subterms.FreshOrderingTest.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `FreshOrderingTest.Order2` of `examples/csf23-subterms/FreshOrderingTest.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf23_subterms.FreshOrderingTest.Order2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FreshOrderingTest.deep _root_.FreshOrderingTest.Order2.deep :=
  FreshOrderingTest.Order2.semantics_iff.2 FreshOrderingTest.Order2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf23_subterms.FreshOrderingTest.Order2.holds via FreshOrderingTest.Order2_proof

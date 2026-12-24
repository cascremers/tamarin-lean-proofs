import Distribution.examples.post17.foo_eligibility.Proofs
import Distribution.examples.post17.foo_eligibility.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `FOO_Eligibility.eligibility` of `examples/post17/foo_eligibility.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.foo_eligibility.eligibility.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FOO_Eligibility.deep _root_.FOO_Eligibility.eligibility.deep :=
  FOO_Eligibility.eligibility.semantics_iff.2 FOO_Eligibility.Elig.eligibility_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.foo_eligibility.eligibility.holds via FOO_Eligibility.Elig.eligibility_proof

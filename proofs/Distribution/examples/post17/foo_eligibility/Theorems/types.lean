import Distribution.examples.post17.foo_eligibility.Proofs
import Distribution.examples.post17.foo_eligibility.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `FOO_Eligibility.types` of `examples/post17/foo_eligibility.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.foo_eligibility.types.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FOO_Eligibility.deep _root_.FOO_Eligibility.types.deep :=
  FOO_Eligibility.types.semantics_iff.2 FOO_Eligibility.Elig.types_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.foo_eligibility.types.holds via FOO_Eligibility.Elig.types_proof

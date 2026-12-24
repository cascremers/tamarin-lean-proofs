import Distribution.examples.Tutorial.Proofs
import Distribution.examples.Tutorial.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Tutorial.Client_auth_injective` of `examples/Tutorial.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.Tutorial.Client_auth_injective.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Tutorial.deep _root_.Tutorial.Client_auth_injective.deep :=
  Tutorial.Client_auth_injective.semantics_iff.2 Tutorial.client_auth_injective
#semantics_holds_axioms TamarinProofs.Distribution.examples.Tutorial.Client_auth_injective.holds via Tutorial.client_auth_injective

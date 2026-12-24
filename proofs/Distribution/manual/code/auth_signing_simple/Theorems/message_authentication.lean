import Distribution.manual.code.auth_signing_simple.Proofs
import Distribution.manual.code.auth_signing_simple.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `auth_signing_simple.message_authentication` of `manual/code/auth-signing-simple.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.auth_signing_simple.message_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.auth_signing_simple.deep _root_.auth_signing_simple.message_authentication.deep :=
  auth_signing_simple.message_authentication.semantics_iff.2 auth_signing_simple.message_authentication_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.auth_signing_simple.message_authentication.holds via auth_signing_simple.message_authentication_proof

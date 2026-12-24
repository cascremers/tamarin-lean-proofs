import Distribution.manual.code.auth_signing.Proofs
import Generated.Correspondence.Distribution.manual.code.auth_signing.Theory
import TamarinDyLean.SemanticsHolds

/-- `auth_signing.message_authentication` of `manual/code/auth-signing.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.auth_signing.message_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.auth_signing.deep _root_.auth_signing.message_authentication.deep :=
  auth_signing.message_authentication.semantics_iff.2 auth_signing.message_authentication_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.auth_signing.message_authentication.holds via auth_signing.message_authentication_proof

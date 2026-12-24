import External.securedrop.Executability.Secrecy_SourceSubmission
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SecureDrop.Secrecy_SourceSubmission` of `corpus-large/securedrop/Executability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.securedrop.Executability.Secrecy_SourceSubmission.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SecureDrop.deep _root_.SecureDrop.Secrecy_SourceSubmission.deep :=
  SecureDrop.Secrecy_SourceSubmission.proof
#semantics_holds_axioms TamarinProofs.Large.securedrop.Executability.Secrecy_SourceSubmission.holds via SecureDrop.Secrecy_SourceSubmission.proof

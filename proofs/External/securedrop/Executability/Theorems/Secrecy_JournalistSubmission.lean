import External.securedrop.Executability.Secrecy_JournalistSubmission
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SecureDrop.Secrecy_JournalistSubmission` of `corpus-large/securedrop/Executability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.securedrop.Executability.Secrecy_JournalistSubmission.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SecureDrop.deep _root_.SecureDrop.Secrecy_JournalistSubmission.deep :=
  SecureDrop.Secrecy_JournalistSubmission.proof
#semantics_holds_axioms TamarinProofs.Large.securedrop.Executability.Secrecy_JournalistSubmission.holds via SecureDrop.Secrecy_JournalistSubmission.proof

import External.ssi_reference.ss_theory.CS39_3_credential_acceptance_precedes_revocation
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.CS39_3_credential_acceptance_precedes_revocation` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.CS39_3_credential_acceptance_precedes_revocation.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.CS39_3_credential_acceptance_precedes_revocation.deep :=
  Reference_SSI.CS39_3_credential_acceptance_precedes_revocation.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.CS39_3_credential_acceptance_precedes_revocation.holds via Reference_SSI.CS39_3_credential_acceptance_precedes_revocation.proof

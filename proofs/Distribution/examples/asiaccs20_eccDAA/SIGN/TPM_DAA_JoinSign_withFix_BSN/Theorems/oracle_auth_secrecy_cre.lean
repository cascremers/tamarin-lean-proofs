import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnCredentialSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_DAA_JoinSign_withFix_BSN.oracle_auth_secrecy_cre` of `examples/asiaccs20-eccDAA/SIGN/TPM_DAA_JoinSign_withFix_BSN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.oracle_auth_secrecy_cre.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_DAA_JoinSign_withFix_BSN.deep _root_.TPM_DAA_JoinSign_withFix_BSN.oracle_auth_secrecy_cre.deep :=
  TPM_DAA_JoinSign_withFix_BSN.oracle_auth_secrecy_cre_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.oracle_auth_secrecy_cre.holds via TPM_DAA_JoinSign_withFix_BSN.oracle_auth_secrecy_cre_proof

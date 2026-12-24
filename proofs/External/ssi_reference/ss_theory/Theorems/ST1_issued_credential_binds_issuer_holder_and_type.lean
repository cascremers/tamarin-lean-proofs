import External.ssi_reference.ss_theory.ST1_issued_credential_binds_issuer_holder_and_type
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.ST1_issued_credential_binds_issuer_holder_and_type` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.ST1_issued_credential_binds_issuer_holder_and_type.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.ST1_issued_credential_binds_issuer_holder_and_type.deep :=
  Reference_SSI.ST1_issued_credential_binds_issuer_holder_and_type.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.ST1_issued_credential_binds_issuer_holder_and_type.holds via Reference_SSI.ST1_issued_credential_binds_issuer_holder_and_type.proof

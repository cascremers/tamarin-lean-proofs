import External.ssi_reference.ss_theory.helper_issued_credential_has_standard_shape
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.helper_issued_credential_has_standard_shape` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.helper_issued_credential_has_standard_shape.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.helper_issued_credential_has_standard_shape.deep :=
  Reference_SSI.helper_issued_credential_has_standard_shape.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.helper_issued_credential_has_standard_shape.holds via Reference_SSI.helper_issued_credential_has_standard_shape.proof

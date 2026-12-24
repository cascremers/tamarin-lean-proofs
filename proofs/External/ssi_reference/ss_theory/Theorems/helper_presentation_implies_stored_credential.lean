import External.ssi_reference.ss_theory.helper_presentation_implies_stored_credential
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.helper_presentation_implies_stored_credential` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.helper_presentation_implies_stored_credential.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.helper_presentation_implies_stored_credential.deep :=
  Reference_SSI.helper_presentation_implies_stored_credential.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.helper_presentation_implies_stored_credential.holds via Reference_SSI.helper_presentation_implies_stored_credential.proof

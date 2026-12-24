import External.ssi_reference.ss_theory.helper_signature_check_implies_item_verification
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.helper_signature_check_implies_item_verification` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.helper_signature_check_implies_item_verification.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.helper_signature_check_implies_item_verification.deep :=
  Reference_SSI.helper_signature_check_implies_item_verification.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.helper_signature_check_implies_item_verification.holds via Reference_SSI.helper_signature_check_implies_item_verification.proof

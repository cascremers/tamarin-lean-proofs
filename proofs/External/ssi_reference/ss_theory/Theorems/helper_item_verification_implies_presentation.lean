import External.ssi_reference.ss_theory.helper_item_verification_implies_presentation
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.helper_item_verification_implies_presentation` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.helper_item_verification_implies_presentation.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.helper_item_verification_implies_presentation.deep :=
  Reference_SSI.helper_item_verification_implies_presentation.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.helper_item_verification_implies_presentation.holds via Reference_SSI.helper_item_verification_implies_presentation.proof

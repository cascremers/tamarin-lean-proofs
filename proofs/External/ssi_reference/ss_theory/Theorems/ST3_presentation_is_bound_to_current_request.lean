import External.ssi_reference.ss_theory.ST3_presentation_is_bound_to_current_request
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.ST3_presentation_is_bound_to_current_request` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.ST3_presentation_is_bound_to_current_request.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.ST3_presentation_is_bound_to_current_request.deep :=
  Reference_SSI.ST3_presentation_is_bound_to_current_request.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.ST3_presentation_is_bound_to_current_request.holds via Reference_SSI.ST3_presentation_is_bound_to_current_request.proof

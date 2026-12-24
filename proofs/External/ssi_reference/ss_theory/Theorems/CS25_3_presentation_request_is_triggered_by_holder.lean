import External.ssi_reference.ss_theory.CS25_3_presentation_request_is_triggered_by_holder
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.CS25_3_presentation_request_is_triggered_by_holder` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.CS25_3_presentation_request_is_triggered_by_holder.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.CS25_3_presentation_request_is_triggered_by_holder.deep :=
  Reference_SSI.CS25_3_presentation_request_is_triggered_by_holder.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.CS25_3_presentation_request_is_triggered_by_holder.holds via Reference_SSI.CS25_3_presentation_request_is_triggered_by_holder.proof

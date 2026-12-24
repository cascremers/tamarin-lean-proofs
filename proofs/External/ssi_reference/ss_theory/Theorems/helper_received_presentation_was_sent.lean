import External.ssi_reference.ss_theory.helper_received_presentation_was_sent
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.helper_received_presentation_was_sent` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.helper_received_presentation_was_sent.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.helper_received_presentation_was_sent.deep :=
  Reference_SSI.helper_received_presentation_was_sent.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.helper_received_presentation_was_sent.holds via Reference_SSI.helper_received_presentation_was_sent.proof

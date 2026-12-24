import External.ssi_reference.ss_theory.Replay.executable_P2_send_two_credential_presentation
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.executable_P2_send_two_credential_presentation` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.executable_P2_send_two_credential_presentation.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.executable_P2_send_two_credential_presentation.deep :=
  Reference_SSI.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.executable_P2_send_two_credential_presentation.holds via Reference_SSI.Replay.proof

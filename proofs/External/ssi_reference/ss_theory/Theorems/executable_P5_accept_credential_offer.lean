import External.ssi_reference.ss_theory.Replay.executable_P5_accept_credential_offer
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.executable_P5_accept_credential_offer` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.executable_P5_accept_credential_offer.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.executable_P5_accept_credential_offer.deep :=
  Reference_SSI.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.executable_P5_accept_credential_offer.holds via Reference_SSI.Replay.proof

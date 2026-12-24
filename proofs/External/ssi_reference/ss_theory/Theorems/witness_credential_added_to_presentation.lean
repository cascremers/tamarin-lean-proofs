import External.ssi_reference.ss_theory.Replay.witness_credential_added_to_presentation
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.witness_credential_added_to_presentation` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.witness_credential_added_to_presentation.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.witness_credential_added_to_presentation.deep :=
  Reference_SSI.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.witness_credential_added_to_presentation.holds via Reference_SSI.Replay.proof

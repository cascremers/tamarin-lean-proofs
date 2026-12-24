import External.ssi_reference.ss_theory.Replay.witness_valid_status_check_and_revocation
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.witness_valid_status_check_and_revocation` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.witness_valid_status_check_and_revocation.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.witness_valid_status_check_and_revocation.deep :=
  Reference_SSI.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.witness_valid_status_check_and_revocation.holds via Reference_SSI.Replay.proof

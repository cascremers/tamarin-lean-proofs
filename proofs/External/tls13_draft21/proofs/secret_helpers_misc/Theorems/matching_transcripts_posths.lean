import External.tls13_draft21.proofs.secret_helpers_misc.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secret_helpers.matching_transcripts_posths` of `corpus-large/tls13-draft21/proofs/secret_helpers.misc.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_misc.matching_transcripts_posths.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.matching_transcripts_posths.deep :=
  TLS_13_secret_helpers.matching_transcripts_posths.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_misc.matching_transcripts_posths.holds via TLS_13_secret_helpers.matching_transcripts_posths.proof

import External.tls13_draft21.proofs.injective_auth.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_lemmas.mutual_transcript_agreement` of `corpus-large/tls13-draft21/proofs/injective_auth.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.injective_auth.mutual_transcript_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.mutual_transcript_agreement.deep :=
  TLS_13_lemmas.mutual_transcript_agreement.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.injective_auth.mutual_transcript_agreement.holds via TLS_13_lemmas.mutual_transcript_agreement.proof

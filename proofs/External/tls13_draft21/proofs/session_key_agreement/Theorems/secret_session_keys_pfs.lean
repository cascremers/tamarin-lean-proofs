import External.tls13_draft21.proofs.session_key_agreement.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_lemmas.secret_session_keys_pfs` of `corpus-large/tls13-draft21/proofs/session_key_agreement.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.session_key_agreement.secret_session_keys_pfs.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.secret_session_keys_pfs.deep :=
  TLS_13_lemmas.secret_session_keys_pfs.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.session_key_agreement.secret_session_keys_pfs.holds via TLS_13_lemmas.secret_session_keys_pfs.proof

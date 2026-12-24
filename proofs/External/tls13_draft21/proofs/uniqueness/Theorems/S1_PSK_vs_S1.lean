import External.tls13_draft21.proofs.uniqueness.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS13_uniqueness.S1_PSK_vs_S1` of `corpus-large/tls13-draft21/proofs/uniqueness.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.uniqueness.S1_PSK_vs_S1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS13_uniqueness.deep _root_.TLS13_uniqueness.S1_PSK_vs_S1.deep :=
  TLS13_uniqueness.S1_PSK_vs_S1.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.uniqueness.S1_PSK_vs_S1.holds via TLS13_uniqueness.S1_PSK_vs_S1.proof

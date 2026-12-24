import External.tls13_draft21.proofs.uniqueness.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS13_uniqueness.one_C1_PSK_DHE_per_tid` of `corpus-large/tls13-draft21/proofs/uniqueness.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.uniqueness.one_C1_PSK_DHE_per_tid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS13_uniqueness.deep _root_.TLS13_uniqueness.one_C1_PSK_DHE_per_tid.deep :=
  TLS13_uniqueness.one_C1_PSK_DHE_per_tid.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.uniqueness.one_C1_PSK_DHE_per_tid.holds via TLS13_uniqueness.one_C1_PSK_DHE_per_tid.proof

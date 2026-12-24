import Distribution.examples.csf17.keylessssl_modified.Csf17KeylessProofs
import Distribution.examples.csf17.keylessssl_modified.Correspondence.Theory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Keyless_SSL_Modified.nonces_unique` of `examples/csf17/keylessssl-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.keylessssl_modified.nonces_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Keyless_SSL_Modified.deep _root_.Keyless_SSL_Modified.nonces_unique.deep :=
  Keyless_SSL_Modified.nonces_unique.semantics_iff.2 Keyless_SSL_Modified.nonces_unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.keylessssl_modified.nonces_unique.holds via Keyless_SSL_Modified.nonces_unique_proof

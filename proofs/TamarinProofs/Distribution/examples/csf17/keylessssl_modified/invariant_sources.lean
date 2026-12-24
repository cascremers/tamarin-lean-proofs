import Distribution.examples.csf17.keylessssl_modified.Csf17KeylessProofs
import Generated.Correspondence.Distribution.examples.csf17.keylessssl_modified.Theory
import TamarinDyLean.SemanticsHolds

/-- `Keyless_SSL_Modified.invariant_sources` of `examples/csf17/keylessssl-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.keylessssl_modified.invariant_sources.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Keyless_SSL_Modified.deep _root_.Keyless_SSL_Modified.invariant_sources.deep :=
  Keyless_SSL_Modified.invariant_sources.semantics_iff.2 Keyless_SSL_Modified.invariant_sources_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.keylessssl_modified.invariant_sources.holds via Keyless_SSL_Modified.invariant_sources_proof

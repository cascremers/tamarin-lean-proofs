import Distribution.examples.csf17.keylessssl_modified.Csf17KeylessInjProofs
import Distribution.examples.csf17.keylessssl_modified.Correspondence.Theory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Keyless_SSL_Modified.injectivity` of `examples/csf17/keylessssl-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.keylessssl_modified.injectivity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Keyless_SSL_Modified.deep _root_.Keyless_SSL_Modified.injectivity.deep :=
  Keyless_SSL_Modified.injectivity.semantics_iff.2 Keyless_SSL_Modified.injectivity_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.keylessssl_modified.injectivity.holds via Keyless_SSL_Modified.injectivity_proof

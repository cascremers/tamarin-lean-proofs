import Distribution.examples.csf17.keylessssl_modified.Replay.exists_detect_no_C_compromise
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Keyless_SSL_Modified.exists_detect_no_C_compromise` of `examples/csf17/keylessssl-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.keylessssl_modified.exists_detect_no_C_compromise.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Keyless_SSL_Modified.deep _root_.Keyless_SSL_Modified.exists_detect_no_C_compromise.deep :=
  Keyless_SSL_Modified.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.keylessssl_modified.exists_detect_no_C_compromise.holds via Keyless_SSL_Modified.Replay.proof

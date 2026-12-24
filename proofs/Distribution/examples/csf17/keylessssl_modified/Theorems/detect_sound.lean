import Distribution.examples.csf17.keylessssl_modified.Csf17KeylessDetectProofs
import Distribution.examples.csf17.keylessssl_modified.Correspondence.LaterMisuseTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Keyless_SSL_Modified.detect_sound` of `examples/csf17/keylessssl-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.keylessssl_modified.detect_sound.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Keyless_SSL_Modified.deep _root_.Keyless_SSL_Modified.detect_sound.deep :=
  Keyless_SSL_Modified.detect_sound.semantics_iff.2 Keyless_SSL_Modified.detect_sound_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.keylessssl_modified.detect_sound.holds via Keyless_SSL_Modified.detect_sound_proof

import Distribution.examples.csf19_wrapping.gcm.Csf19GcmKeyProofs
import Distribution.examples.csf19_wrapping.gcm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PKCS11_aead.Key_UniqueLevelandHandle` of `examples/csf19-wrapping/gcm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf19_wrapping.gcm.Key_UniqueLevelandHandle.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PKCS11_aead.deep _root_.PKCS11_aead.Key_UniqueLevelandHandle.deep :=
  PKCS11_aead.Key_UniqueLevelandHandle.semantics_iff.2 PKCS11_aead.KeyProofs.Key_UniqueLevelandHandle_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf19_wrapping.gcm.Key_UniqueLevelandHandle.holds via PKCS11_aead.KeyProofs.Key_UniqueLevelandHandle_proof

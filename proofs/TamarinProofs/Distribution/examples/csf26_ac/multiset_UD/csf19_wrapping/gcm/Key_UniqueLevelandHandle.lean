import Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.gcm.AcGcmUniqueKeyProofs
import Generated.Correspondence.Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.gcm.Theory
import TamarinDyLean.SemanticsHolds

/-- `PKCS11_aead.Key_UniqueLevelandHandle` of `examples/csf26-ac/multiset-UD/csf19-wrapping/gcm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.gcm.Key_UniqueLevelandHandle.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PKCS11_aead.deep _root_.PKCS11_aead.Key_UniqueLevelandHandle.deep :=
  PKCS11_aead.Key_UniqueLevelandHandle.semantics_iff.2 PKCS11_aead.AcKeyProofs.Key_UniqueLevelandHandle_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.gcm.Key_UniqueLevelandHandle.holds via PKCS11_aead.AcKeyProofs.Key_UniqueLevelandHandle_proof

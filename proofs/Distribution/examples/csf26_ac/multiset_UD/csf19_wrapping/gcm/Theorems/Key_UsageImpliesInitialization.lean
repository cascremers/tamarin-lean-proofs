import Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.gcm.BeyondACGcmProofs
import Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.gcm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PKCS11_aead.Key_UsageImpliesInitialization` of `examples/csf26-ac/multiset-UD/csf19-wrapping/gcm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.gcm.Key_UsageImpliesInitialization.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PKCS11_aead.deep _root_.PKCS11_aead.Key_UsageImpliesInitialization.deep :=
  PKCS11_aead.Key_UsageImpliesInitialization.semantics_iff.2 PKCS11_aead.Key_UsageImpliesInitialization_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.gcm.Key_UsageImpliesInitialization.holds via PKCS11_aead.Key_UsageImpliesInitialization_proof

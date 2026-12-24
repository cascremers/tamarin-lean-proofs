import Distribution.examples.csf19_wrapping.siv.Csf19SivKeyProofs
import Distribution.examples.csf19_wrapping.siv.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PKCS11_siv.Key_UniqueLevelandHandle` of `examples/csf19-wrapping/siv.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf19_wrapping.siv.Key_UniqueLevelandHandle.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PKCS11_siv.deep _root_.PKCS11_siv.Key_UniqueLevelandHandle.deep :=
  PKCS11_siv.Key_UniqueLevelandHandle.semantics_iff.2 PKCS11_siv.KeyProofs.Key_UniqueLevelandHandle_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf19_wrapping.siv.Key_UniqueLevelandHandle.holds via PKCS11_siv.KeyProofs.Key_UniqueLevelandHandle_proof

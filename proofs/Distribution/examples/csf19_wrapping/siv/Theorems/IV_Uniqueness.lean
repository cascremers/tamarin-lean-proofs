import Distribution.examples.csf19_wrapping.siv.Csf19SivProofs
import Distribution.examples.csf19_wrapping.siv.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PKCS11_siv.IV_Uniqueness` of `examples/csf19-wrapping/siv.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf19_wrapping.siv.IV_Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PKCS11_siv.deep _root_.PKCS11_siv.IV_Uniqueness.deep :=
  PKCS11_siv.IV_Uniqueness.semantics_iff.2 PKCS11_siv.IV_Uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf19_wrapping.siv.IV_Uniqueness.holds via PKCS11_siv.IV_Uniqueness_proof

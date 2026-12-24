import Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.siv.BeyondACSivProofs
import Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.siv.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PKCS11_siv.Counter_Monotonicity` of `examples/csf26-ac/multiset-UD/csf19-wrapping/siv.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.siv.Counter_Monotonicity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PKCS11_siv.deep _root_.PKCS11_siv.Counter_Monotonicity.deep :=
  PKCS11_siv.Counter_Monotonicity.semantics_iff.2 PKCS11_siv.Counter_Monotonicity_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.siv.Counter_Monotonicity.holds via PKCS11_siv.Counter_Monotonicity_proof

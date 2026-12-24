import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecOOBo.BluetoothBredrSecJWSecOOBoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecOOBo.secJW_secOOBo_functional` of `examples/esorics23-bluetooth/models/bredr+SecJWSecOOBo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecOOBo.secJW_secOOBo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecOOBo.deep _root_.BluetoothClassicPairing_SecJWSecOOBo.secJW_secOOBo_functional.deep :=
  BluetoothClassicPairing_SecJWSecOOBo.secJW_secOOBo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecOOBo.secJW_secOOBo_functional.fails via BluetoothClassicPairing_SecJWSecOOBo.secJW_secOOBo_functional_refutation

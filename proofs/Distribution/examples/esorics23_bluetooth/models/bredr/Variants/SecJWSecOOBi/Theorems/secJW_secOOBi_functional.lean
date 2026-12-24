import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecOOBi.BluetoothBredrSecJWSecOOBiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecOOBi.secJW_secOOBi_functional` of `examples/esorics23-bluetooth/models/bredr+SecJWSecOOBi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecOOBi.secJW_secOOBi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecOOBi.deep _root_.BluetoothClassicPairing_SecJWSecOOBi.secJW_secOOBi_functional.deep :=
  BluetoothClassicPairing_SecJWSecOOBi.secJW_secOOBi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecOOBi.secJW_secOOBi_functional.fails via BluetoothClassicPairing_SecJWSecOOBi.secJW_secOOBi_functional_refutation

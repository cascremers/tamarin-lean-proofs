import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecOOBi.BluetoothBleSecJWSecOOBiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWSecOOBi.secJW_secOOBi_functional` of `examples/esorics23-bluetooth/models/ble+SecJWSecOOBi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecOOBi.secJW_secOOBi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWSecOOBi.deep _root_.BluetoothLowEnergyPairing_SecJWSecOOBi.secJW_secOOBi_functional.deep :=
  BluetoothLowEnergyPairing_SecJWSecOOBi.secJW_secOOBi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecOOBi.secJW_secOOBi_functional.fails via BluetoothLowEnergyPairing_SecJWSecOOBi.secJW_secOOBi_functional_refutation

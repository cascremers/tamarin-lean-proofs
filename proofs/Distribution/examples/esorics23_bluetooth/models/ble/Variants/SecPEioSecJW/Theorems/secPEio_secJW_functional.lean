import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioSecJW.BluetoothBleSecPEioSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEioSecJW.secPEio_secJW_functional` of `examples/esorics23-bluetooth/models/ble+SecPEioSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioSecJW.secPEio_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEioSecJW.deep _root_.BluetoothLowEnergyPairing_SecPEioSecJW.secPEio_secJW_functional.deep :=
  BluetoothLowEnergyPairing_SecPEioSecJW.secPEio_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioSecJW.secPEio_secJW_functional.fails via BluetoothLowEnergyPairing_SecPEioSecJW.secPEio_secJW_functional_refutation

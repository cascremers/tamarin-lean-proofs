import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecJW.BluetoothBleSecNCSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCSecJW.secNC_secJW_functional` of `examples/esorics23-bluetooth/models/ble+SecNCSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecJW.secNC_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCSecJW.deep _root_.BluetoothLowEnergyPairing_SecNCSecJW.secNC_secJW_functional.deep :=
  BluetoothLowEnergyPairing_SecNCSecJW.secNC_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecJW.secNC_secJW_functional.fails via BluetoothLowEnergyPairing_SecNCSecJW.secNC_secJW_functional_refutation

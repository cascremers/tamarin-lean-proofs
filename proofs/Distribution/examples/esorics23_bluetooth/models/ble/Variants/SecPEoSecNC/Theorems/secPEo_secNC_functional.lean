import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoSecNC.BluetoothBleSecPEoSecNCFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEoSecNC.secPEo_secNC_functional` of `examples/esorics23-bluetooth/models/ble+SecPEoSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoSecNC.secPEo_secNC_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEoSecNC.deep _root_.BluetoothLowEnergyPairing_SecPEoSecNC.secPEo_secNC_functional.deep :=
  BluetoothLowEnergyPairing_SecPEoSecNC.secPEo_secNC_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoSecNC.secPEo_secNC_functional.fails via BluetoothLowEnergyPairing_SecPEoSecNC.secPEo_secNC_functional_refutation

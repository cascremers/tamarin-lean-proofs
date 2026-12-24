import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecPEo.BluetoothBleSecNCSecPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCSecPEo.secNC_secPEo_functional` of `examples/esorics23-bluetooth/models/ble+SecNCSecPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecPEo.secNC_secPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCSecPEo.deep _root_.BluetoothLowEnergyPairing_SecNCSecPEo.secNC_secPEo_functional.deep :=
  BluetoothLowEnergyPairing_SecNCSecPEo.secNC_secPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecPEo.secNC_secPEo_functional.fails via BluetoothLowEnergyPairing_SecNCSecPEo.secNC_secPEo_functional_refutation

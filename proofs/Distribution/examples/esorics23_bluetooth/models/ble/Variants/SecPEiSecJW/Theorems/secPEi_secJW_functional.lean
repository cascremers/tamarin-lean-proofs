import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiSecJW.BluetoothBleSecPEiSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEiSecJW.secPEi_secJW_functional` of `examples/esorics23-bluetooth/models/ble+SecPEiSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiSecJW.secPEi_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEiSecJW.deep _root_.BluetoothLowEnergyPairing_SecPEiSecJW.secPEi_secJW_functional.deep :=
  BluetoothLowEnergyPairing_SecPEiSecJW.secPEi_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiSecJW.secPEi_secJW_functional.fails via BluetoothLowEnergyPairing_SecPEiSecJW.secPEi_secJW_functional_refutation

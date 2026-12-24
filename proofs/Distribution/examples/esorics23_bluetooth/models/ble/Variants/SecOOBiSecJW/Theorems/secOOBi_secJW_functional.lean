import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiSecJW.BluetoothBleSecOOBiSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBiSecJW.secOOBi_secJW_functional` of `examples/esorics23-bluetooth/models/ble+SecOOBiSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiSecJW.secOOBi_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBiSecJW.deep _root_.BluetoothLowEnergyPairing_SecOOBiSecJW.secOOBi_secJW_functional.deep :=
  BluetoothLowEnergyPairing_SecOOBiSecJW.secOOBi_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiSecJW.secOOBi_secJW_functional.fails via BluetoothLowEnergyPairing_SecOOBiSecJW.secOOBi_secJW_functional_refutation

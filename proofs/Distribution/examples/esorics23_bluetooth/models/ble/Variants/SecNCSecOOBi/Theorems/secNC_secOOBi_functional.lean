import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecOOBi.BluetoothBleSecNCSecOOBiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCSecOOBi.secNC_secOOBi_functional` of `examples/esorics23-bluetooth/models/ble+SecNCSecOOBi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecOOBi.secNC_secOOBi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCSecOOBi.deep _root_.BluetoothLowEnergyPairing_SecNCSecOOBi.secNC_secOOBi_functional.deep :=
  BluetoothLowEnergyPairing_SecNCSecOOBi.secNC_secOOBi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecOOBi.secNC_secOOBi_functional.fails via BluetoothLowEnergyPairing_SecNCSecOOBi.secNC_secOOBi_functional_refutation

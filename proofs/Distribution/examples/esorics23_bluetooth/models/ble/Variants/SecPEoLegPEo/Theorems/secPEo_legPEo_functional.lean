import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoLegPEo.BluetoothBleSecPEoLegPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEoLegPEo.secPEo_legPEo_functional` of `examples/esorics23-bluetooth/models/ble+SecPEoLegPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoLegPEo.secPEo_legPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEoLegPEo.deep _root_.BluetoothLowEnergyPairing_SecPEoLegPEo.secPEo_legPEo_functional.deep :=
  BluetoothLowEnergyPairing_SecPEoLegPEo.secPEo_legPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoLegPEo.secPEo_legPEo_functional.fails via BluetoothLowEnergyPairing_SecPEoLegPEo.secPEo_legPEo_functional_refutation

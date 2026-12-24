import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegPEo.BluetoothBleSecNCLegPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCLegPEo.secNC_legPEo_functional` of `examples/esorics23-bluetooth/models/ble+SecNCLegPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegPEo.secNC_legPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCLegPEo.deep _root_.BluetoothLowEnergyPairing_SecNCLegPEo.secNC_legPEo_functional.deep :=
  BluetoothLowEnergyPairing_SecNCLegPEo.secNC_legPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegPEo.secNC_legPEo_functional.fails via BluetoothLowEnergyPairing_SecNCLegPEo.secNC_legPEo_functional_refutation

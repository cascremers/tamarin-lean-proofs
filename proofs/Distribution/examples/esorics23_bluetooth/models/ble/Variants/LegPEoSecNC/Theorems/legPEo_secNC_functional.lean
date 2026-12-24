import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecNC.BluetoothBleLegPEoSecNCFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEoSecNC.legPEo_secNC_functional` of `examples/esorics23-bluetooth/models/ble+LegPEoSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecNC.legPEo_secNC_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEoSecNC.deep _root_.BluetoothLowEnergyPairing_LegPEoSecNC.legPEo_secNC_functional.deep :=
  BluetoothLowEnergyPairing_LegPEoSecNC.legPEo_secNC_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecNC.legPEo_secNC_functional.fails via BluetoothLowEnergyPairing_LegPEoSecNC.legPEo_secNC_functional_refutation

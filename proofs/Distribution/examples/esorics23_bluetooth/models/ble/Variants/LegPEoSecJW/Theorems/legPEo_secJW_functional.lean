import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecJW.BluetoothBleLegPEoSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEoSecJW.legPEo_secJW_functional` of `examples/esorics23-bluetooth/models/ble+LegPEoSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecJW.legPEo_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEoSecJW.deep _root_.BluetoothLowEnergyPairing_LegPEoSecJW.legPEo_secJW_functional.deep :=
  BluetoothLowEnergyPairing_LegPEoSecJW.legPEo_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecJW.legPEo_secJW_functional.fails via BluetoothLowEnergyPairing_LegPEoSecJW.legPEo_secJW_functional_refutation

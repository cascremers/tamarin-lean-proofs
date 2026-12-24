import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioSecJW.BluetoothBleLegPEioSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEioSecJW.legPEio_secJW_functional` of `examples/esorics23-bluetooth/models/ble+LegPEioSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioSecJW.legPEio_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEioSecJW.deep _root_.BluetoothLowEnergyPairing_LegPEioSecJW.legPEio_secJW_functional.deep :=
  BluetoothLowEnergyPairing_LegPEioSecJW.legPEio_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioSecJW.legPEio_secJW_functional.fails via BluetoothLowEnergyPairing_LegPEioSecJW.legPEio_secJW_functional_refutation

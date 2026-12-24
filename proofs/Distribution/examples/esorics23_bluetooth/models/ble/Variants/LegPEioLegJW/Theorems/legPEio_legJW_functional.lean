import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioLegJW.BluetoothBleLegPEioLegJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEioLegJW.legPEio_legJW_functional` of `examples/esorics23-bluetooth/models/ble+LegPEioLegJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioLegJW.legPEio_legJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEioLegJW.deep _root_.BluetoothLowEnergyPairing_LegPEioLegJW.legPEio_legJW_functional.deep :=
  BluetoothLowEnergyPairing_LegPEioLegJW.legPEio_legJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioLegJW.legPEio_legJW_functional.fails via BluetoothLowEnergyPairing_LegPEioLegJW.legPEio_legJW_functional_refutation

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegPEo.BluetoothBleLegJWLegPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWLegPEo.legJW_legPEo_functional` of `examples/esorics23-bluetooth/models/ble+LegJWLegPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEo.legJW_legPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWLegPEo.deep _root_.BluetoothLowEnergyPairing_LegJWLegPEo.legJW_legPEo_functional.deep :=
  BluetoothLowEnergyPairing_LegJWLegPEo.legJW_legPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEo.legJW_legPEo_functional.fails via BluetoothLowEnergyPairing_LegJWLegPEo.legJW_legPEo_functional_refutation

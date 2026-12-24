import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegPEi.BluetoothBleLegJWLegPEiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWLegPEi.legJW_legPEi_functional` of `examples/esorics23-bluetooth/models/ble+LegJWLegPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEi.legJW_legPEi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWLegPEi.deep _root_.BluetoothLowEnergyPairing_LegJWLegPEi.legJW_legPEi_functional.deep :=
  BluetoothLowEnergyPairing_LegJWLegPEi.legJW_legPEi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEi.legJW_legPEi_functional.fails via BluetoothLowEnergyPairing_LegJWLegPEi.legJW_legPEi_functional_refutation

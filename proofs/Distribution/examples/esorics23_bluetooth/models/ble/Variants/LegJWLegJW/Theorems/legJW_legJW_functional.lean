import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegJW.BluetoothBleLegJWLegJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWLegJW.legJW_legJW_functional` of `examples/esorics23-bluetooth/models/ble+LegJWLegJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegJW.legJW_legJW_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWLegJW.deep _root_.BluetoothLowEnergyPairing_LegJWLegJW.legJW_legJW_functional.deep :=
  BluetoothLowEnergyPairing_LegJWLegJW.legJW_legJW_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegJW.legJW_legJW_functional.holds via BluetoothLowEnergyPairing_LegJWLegJW.legJW_legJW_functional_proof

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecJW.BluetoothBleLegJWSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecJW.legJW_secJW_functional` of `examples/esorics23-bluetooth/models/ble+LegJWSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecJW.legJW_secJW_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecJW.deep _root_.BluetoothLowEnergyPairing_LegJWSecJW.legJW_secJW_functional.deep :=
  BluetoothLowEnergyPairing_LegJWSecJW.legJW_secJW_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecJW.legJW_secJW_functional.holds via BluetoothLowEnergyPairing_LegJWSecJW.legJW_secJW_functional_proof

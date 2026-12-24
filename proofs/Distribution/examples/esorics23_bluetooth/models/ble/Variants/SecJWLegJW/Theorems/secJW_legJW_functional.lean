import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegJW.BluetoothBleSecJWLegJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWLegJW.secJW_legJW_functional` of `examples/esorics23-bluetooth/models/ble+SecJWLegJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegJW.secJW_legJW_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWLegJW.deep _root_.BluetoothLowEnergyPairing_SecJWLegJW.secJW_legJW_functional.deep :=
  BluetoothLowEnergyPairing_SecJWLegJW.secJW_legJW_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegJW.secJW_legJW_functional.holds via BluetoothLowEnergyPairing_SecJWLegJW.secJW_legJW_functional_proof

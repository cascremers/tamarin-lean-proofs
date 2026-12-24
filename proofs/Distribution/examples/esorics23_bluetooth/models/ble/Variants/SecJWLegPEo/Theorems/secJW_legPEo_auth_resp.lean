import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegPEo.BluetoothBleSecJWLegPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWLegPEo.secJW_legPEo_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecJWLegPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEo.secJW_legPEo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWLegPEo.deep _root_.BluetoothLowEnergyPairing_SecJWLegPEo.secJW_legPEo_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecJWLegPEo.secJW_legPEo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEo.secJW_legPEo_auth_resp.holds via BluetoothLowEnergyPairing_SecJWLegPEo.secJW_legPEo_auth_resp_proof

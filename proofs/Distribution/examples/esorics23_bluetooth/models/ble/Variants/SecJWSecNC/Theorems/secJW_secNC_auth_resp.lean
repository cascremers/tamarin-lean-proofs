import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecNC.BluetoothBleSecJWSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWSecNC.secJW_secNC_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecJWSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecNC.secJW_secNC_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWSecNC.deep _root_.BluetoothLowEnergyPairing_SecJWSecNC.secJW_secNC_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecJWSecNC.secJW_secNC_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecNC.secJW_secNC_auth_resp.holds via BluetoothLowEnergyPairing_SecJWSecNC.secJW_secNC_auth_resp_proof

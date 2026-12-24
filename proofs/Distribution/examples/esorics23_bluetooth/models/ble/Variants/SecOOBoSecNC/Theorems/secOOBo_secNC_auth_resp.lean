import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecNC.BluetoothBleSecOOBoSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBoSecNC.secOOBo_secNC_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecOOBoSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBoSecNC.secOOBo_secNC_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBoSecNC.deep _root_.BluetoothLowEnergyPairing_SecOOBoSecNC.secOOBo_secNC_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecOOBoSecNC.secOOBo_secNC_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBoSecNC.secOOBo_secNC_auth_resp.holds via BluetoothLowEnergyPairing_SecOOBoSecNC.secOOBo_secNC_auth_resp_proof

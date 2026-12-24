import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiSecNC.BluetoothBleSecOOBiSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBiSecNC.secOOBi_secNC_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecOOBiSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiSecNC.secOOBi_secNC_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBiSecNC.deep _root_.BluetoothLowEnergyPairing_SecOOBiSecNC.secOOBi_secNC_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecOOBiSecNC.secOOBi_secNC_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiSecNC.secOOBi_secNC_auth_resp.holds via BluetoothLowEnergyPairing_SecOOBiSecNC.secOOBi_secNC_auth_resp_proof

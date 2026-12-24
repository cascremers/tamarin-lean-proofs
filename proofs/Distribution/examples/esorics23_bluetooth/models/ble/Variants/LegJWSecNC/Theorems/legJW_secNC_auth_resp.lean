import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecNC.BluetoothBleLegJWSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegJWSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecNC.legJW_secNC_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecNC.deep _root_.BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecNC.legJW_secNC_auth_resp.holds via BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_auth_resp_proof

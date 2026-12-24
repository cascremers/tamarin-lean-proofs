import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecNC.BluetoothBredrSecJWSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecNC.secJW_secNC_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecJWSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecNC.secJW_secNC_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecNC.deep _root_.BluetoothClassicPairing_SecJWSecNC.secJW_secNC_auth_resp.deep :=
  BluetoothClassicPairing_SecJWSecNC.secJW_secNC_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecNC.secJW_secNC_auth_resp.holds via BluetoothClassicPairing_SecJWSecNC.secJW_secNC_auth_resp_proof

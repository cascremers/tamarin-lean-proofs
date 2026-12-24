import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecNC.BluetoothBredrSecOOBoSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecOOBoSecNC.secOOBo_secNC_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecOOBoSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecNC.secOOBo_secNC_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecOOBoSecNC.deep _root_.BluetoothClassicPairing_SecOOBoSecNC.secOOBo_secNC_auth_resp.deep :=
  BluetoothClassicPairing_SecOOBoSecNC.secOOBo_secNC_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecNC.secOOBo_secNC_auth_resp.holds via BluetoothClassicPairing_SecOOBoSecNC.secOOBo_secNC_auth_resp_proof

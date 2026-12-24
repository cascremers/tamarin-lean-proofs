import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecPEo.BluetoothBredrSecJWSecPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecPEo.secJW_secPEo_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecJWSecPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEo.secJW_secPEo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecPEo.deep _root_.BluetoothClassicPairing_SecJWSecPEo.secJW_secPEo_auth_resp.deep :=
  BluetoothClassicPairing_SecJWSecPEo.secJW_secPEo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEo.secJW_secPEo_auth_resp.holds via BluetoothClassicPairing_SecJWSecPEo.secJW_secPEo_auth_resp_proof

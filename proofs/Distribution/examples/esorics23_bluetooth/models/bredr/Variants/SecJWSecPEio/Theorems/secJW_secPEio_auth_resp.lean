import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecPEio.BluetoothBredrSecJWSecPEioSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecPEio.secJW_secPEio_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecJWSecPEio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEio.secJW_secPEio_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecPEio.deep _root_.BluetoothClassicPairing_SecJWSecPEio.secJW_secPEio_auth_resp.deep :=
  BluetoothClassicPairing_SecJWSecPEio.secJW_secPEio_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEio.secJW_secPEio_auth_resp.holds via BluetoothClassicPairing_SecJWSecPEio.secJW_secPEio_auth_resp_proof

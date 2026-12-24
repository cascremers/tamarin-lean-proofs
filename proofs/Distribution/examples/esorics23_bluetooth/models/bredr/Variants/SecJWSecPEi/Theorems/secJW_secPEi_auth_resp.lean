import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecPEi.BluetoothBredrSecJWSecPEiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecJWSecPEi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEi.secJW_secPEi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecPEi.deep _root_.BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_auth_resp.deep :=
  BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEi.secJW_secPEi_auth_resp.holds via BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_auth_resp_proof

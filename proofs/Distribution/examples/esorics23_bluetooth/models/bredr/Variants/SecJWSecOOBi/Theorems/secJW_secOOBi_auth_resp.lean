import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecOOBi.BluetoothBredrSecJWSecOOBiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecOOBi.secJW_secOOBi_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecJWSecOOBi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecOOBi.secJW_secOOBi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecOOBi.deep _root_.BluetoothClassicPairing_SecJWSecOOBi.secJW_secOOBi_auth_resp.deep :=
  BluetoothClassicPairing_SecJWSecOOBi.secJW_secOOBi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecOOBi.secJW_secOOBi_auth_resp.holds via BluetoothClassicPairing_SecJWSecOOBi.secJW_secOOBi_auth_resp_proof

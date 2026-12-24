import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWLegPINi.BluetoothBredrSecJWLegPINiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWLegPINi.secJW_legPINi_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecJWLegPINi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWLegPINi.secJW_legPINi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWLegPINi.deep _root_.BluetoothClassicPairing_SecJWLegPINi.secJW_legPINi_auth_resp.deep :=
  BluetoothClassicPairing_SecJWLegPINi.secJW_legPINi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWLegPINi.secJW_legPINi_auth_resp.holds via BluetoothClassicPairing_SecJWLegPINi.secJW_legPINi_auth_resp_proof

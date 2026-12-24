import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWLegPINo.BluetoothBredrSecJWLegPINoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWLegPINo.secJW_legPINo_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecJWLegPINo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWLegPINo.secJW_legPINo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWLegPINo.deep _root_.BluetoothClassicPairing_SecJWLegPINo.secJW_legPINo_auth_resp.deep :=
  BluetoothClassicPairing_SecJWLegPINo.secJW_legPINo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWLegPINo.secJW_legPINo_auth_resp.holds via BluetoothClassicPairing_SecJWLegPINo.secJW_legPINo_auth_resp_proof

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegPEi.BluetoothBleSecJWLegPEiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWLegPEi.secJW_legPEi_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecJWLegPEi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEi.secJW_legPEi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWLegPEi.deep _root_.BluetoothLowEnergyPairing_SecJWLegPEi.secJW_legPEi_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecJWLegPEi.secJW_legPEi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEi.secJW_legPEi_auth_resp.holds via BluetoothLowEnergyPairing_SecJWLegPEi.secJW_legPEi_auth_resp_proof

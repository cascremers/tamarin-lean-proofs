import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegPEio.BluetoothBleSecJWLegPEioSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWLegPEio.secJW_legPEio_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecJWLegPEio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEio.secJW_legPEio_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWLegPEio.deep _root_.BluetoothLowEnergyPairing_SecJWLegPEio.secJW_legPEio_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecJWLegPEio.secJW_legPEio_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEio.secJW_legPEio_auth_resp.holds via BluetoothLowEnergyPairing_SecJWLegPEio.secJW_legPEio_auth_resp_proof

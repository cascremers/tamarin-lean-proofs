import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecPEio.BluetoothBleSecJWSecPEioSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWSecPEio.secJW_secPEio_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecJWSecPEio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecPEio.secJW_secPEio_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWSecPEio.deep _root_.BluetoothLowEnergyPairing_SecJWSecPEio.secJW_secPEio_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecJWSecPEio.secJW_secPEio_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecPEio.secJW_secPEio_auth_resp.holds via BluetoothLowEnergyPairing_SecJWSecPEio.secJW_secPEio_auth_resp_proof

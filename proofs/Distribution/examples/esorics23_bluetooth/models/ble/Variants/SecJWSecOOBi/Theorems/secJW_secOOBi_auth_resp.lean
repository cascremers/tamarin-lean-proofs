import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecOOBi.BluetoothBleSecJWSecOOBiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWSecOOBi.secJW_secOOBi_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecJWSecOOBi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecOOBi.secJW_secOOBi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWSecOOBi.deep _root_.BluetoothLowEnergyPairing_SecJWSecOOBi.secJW_secOOBi_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecJWSecOOBi.secJW_secOOBi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecOOBi.secJW_secOOBi_auth_resp.holds via BluetoothLowEnergyPairing_SecJWSecOOBi.secJW_secOOBi_auth_resp_proof

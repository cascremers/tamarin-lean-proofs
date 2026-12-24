import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecOOBi.BluetoothBleSecNCSecOOBiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCSecOOBi.secNC_secOOBi_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecNCSecOOBi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecOOBi.secNC_secOOBi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCSecOOBi.deep _root_.BluetoothLowEnergyPairing_SecNCSecOOBi.secNC_secOOBi_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecNCSecOOBi.secNC_secOOBi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecOOBi.secNC_secOOBi_auth_resp.holds via BluetoothLowEnergyPairing_SecNCSecOOBi.secNC_secOOBi_auth_resp_proof

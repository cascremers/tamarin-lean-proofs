import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoLegPEo.BluetoothBleSecPEoLegPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEoLegPEo.secPEo_legPEo_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecPEoLegPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoLegPEo.secPEo_legPEo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEoLegPEo.deep _root_.BluetoothLowEnergyPairing_SecPEoLegPEo.secPEo_legPEo_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecPEoLegPEo.secPEo_legPEo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoLegPEo.secPEo_legPEo_auth_resp.holds via BluetoothLowEnergyPairing_SecPEoLegPEo.secPEo_legPEo_auth_resp_proof

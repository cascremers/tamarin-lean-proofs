import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecPEo.BluetoothBleLegJWSecPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecPEo.legJW_secPEo_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegJWSecPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEo.legJW_secPEo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecPEo.deep _root_.BluetoothLowEnergyPairing_LegJWSecPEo.legJW_secPEo_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegJWSecPEo.legJW_secPEo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEo.legJW_secPEo_auth_resp.holds via BluetoothLowEnergyPairing_LegJWSecPEo.legJW_secPEo_auth_resp_proof

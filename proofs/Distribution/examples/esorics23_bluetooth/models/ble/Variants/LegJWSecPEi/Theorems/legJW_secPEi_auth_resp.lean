import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecPEi.BluetoothBleLegJWSecPEiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegJWSecPEi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEi.legJW_secPEi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecPEi.deep _root_.BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEi.legJW_secPEi_auth_resp.holds via BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_auth_resp_proof

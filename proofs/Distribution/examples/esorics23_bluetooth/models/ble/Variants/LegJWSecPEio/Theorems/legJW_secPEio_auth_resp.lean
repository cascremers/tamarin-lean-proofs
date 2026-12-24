import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecPEio.BluetoothBleLegJWSecPEioSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegJWSecPEio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEio.legJW_secPEio_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecPEio.deep _root_.BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEio.legJW_secPEio_auth_resp.holds via BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_auth_resp_proof

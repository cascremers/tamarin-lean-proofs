import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegPEio.BluetoothBleLegJWLegPEioSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWLegPEio.legJW_legPEio_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegJWLegPEio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEio.legJW_legPEio_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWLegPEio.deep _root_.BluetoothLowEnergyPairing_LegJWLegPEio.legJW_legPEio_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegJWLegPEio.legJW_legPEio_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEio.legJW_legPEio_auth_resp.holds via BluetoothLowEnergyPairing_LegJWLegPEio.legJW_legPEio_auth_resp_proof

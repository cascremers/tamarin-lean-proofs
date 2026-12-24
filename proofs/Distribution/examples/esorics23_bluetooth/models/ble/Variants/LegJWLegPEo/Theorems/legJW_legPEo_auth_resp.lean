import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegPEo.BluetoothBleLegJWLegPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWLegPEo.legJW_legPEo_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegJWLegPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEo.legJW_legPEo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWLegPEo.deep _root_.BluetoothLowEnergyPairing_LegJWLegPEo.legJW_legPEo_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegJWLegPEo.legJW_legPEo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEo.legJW_legPEo_auth_resp.holds via BluetoothLowEnergyPairing_LegJWLegPEo.legJW_legPEo_auth_resp_proof

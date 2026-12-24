import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegPEi.BluetoothBleLegJWLegPEiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWLegPEi.legJW_legPEi_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegJWLegPEi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEi.legJW_legPEi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWLegPEi.deep _root_.BluetoothLowEnergyPairing_LegJWLegPEi.legJW_legPEi_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegJWLegPEi.legJW_legPEi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegPEi.legJW_legPEi_auth_resp.holds via BluetoothLowEnergyPairing_LegJWLegPEi.legJW_legPEi_auth_resp_proof

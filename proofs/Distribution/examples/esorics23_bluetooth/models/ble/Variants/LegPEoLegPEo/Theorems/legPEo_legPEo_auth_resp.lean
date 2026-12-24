import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegPEo.BluetoothBleLegPEoLegPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEoLegPEo.legPEo_legPEo_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegPEoLegPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoLegPEo.legPEo_legPEo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEoLegPEo.deep _root_.BluetoothLowEnergyPairing_LegPEoLegPEo.legPEo_legPEo_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegPEoLegPEo.legPEo_legPEo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoLegPEo.legPEo_legPEo_auth_resp.holds via BluetoothLowEnergyPairing_LegPEoLegPEo.legPEo_legPEo_auth_resp_proof

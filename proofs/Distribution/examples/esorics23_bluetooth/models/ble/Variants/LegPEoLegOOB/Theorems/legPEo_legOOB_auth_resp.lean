import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegOOB.BluetoothBleLegPEoLegOOBSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEoLegOOB.legPEo_legOOB_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegPEoLegOOB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoLegOOB.legPEo_legOOB_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEoLegOOB.deep _root_.BluetoothLowEnergyPairing_LegPEoLegOOB.legPEo_legOOB_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegPEoLegOOB.legPEo_legOOB_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoLegOOB.legPEo_legOOB_auth_resp.holds via BluetoothLowEnergyPairing_LegPEoLegOOB.legPEo_legOOB_auth_resp_proof

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegOOB.BluetoothBleLegJWLegOOBSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWLegOOB.legJW_legOOB_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegJWLegOOB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegOOB.legJW_legOOB_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWLegOOB.deep _root_.BluetoothLowEnergyPairing_LegJWLegOOB.legJW_legOOB_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegJWLegOOB.legJW_legOOB_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegOOB.legJW_legOOB_auth_resp.holds via BluetoothLowEnergyPairing_LegJWLegOOB.legJW_legOOB_auth_resp_proof

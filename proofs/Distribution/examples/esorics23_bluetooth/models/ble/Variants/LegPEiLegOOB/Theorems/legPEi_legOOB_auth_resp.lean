import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiLegOOB.BluetoothBleLegPEiLegOOBSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEiLegOOB.legPEi_legOOB_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegPEiLegOOB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiLegOOB.legPEi_legOOB_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEiLegOOB.deep _root_.BluetoothLowEnergyPairing_LegPEiLegOOB.legPEi_legOOB_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegPEiLegOOB.legPEi_legOOB_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiLegOOB.legPEi_legOOB_auth_resp.holds via BluetoothLowEnergyPairing_LegPEiLegOOB.legPEi_legOOB_auth_resp_proof

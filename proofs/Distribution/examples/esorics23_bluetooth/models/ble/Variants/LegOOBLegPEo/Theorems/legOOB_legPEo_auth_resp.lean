import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegPEo.BluetoothBleLegOOBLegPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBLegPEo.legOOB_legPEo_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegOOBLegPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegPEo.legOOB_legPEo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBLegPEo.deep _root_.BluetoothLowEnergyPairing_LegOOBLegPEo.legOOB_legPEo_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegOOBLegPEo.legOOB_legPEo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegPEo.legOOB_legPEo_auth_resp.holds via BluetoothLowEnergyPairing_LegOOBLegPEo.legOOB_legPEo_auth_resp_proof

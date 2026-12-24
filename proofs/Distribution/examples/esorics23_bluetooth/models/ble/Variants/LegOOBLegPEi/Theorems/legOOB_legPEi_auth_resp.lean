import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegPEi.BluetoothBleLegOOBLegPEiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBLegPEi.legOOB_legPEi_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegOOBLegPEi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegPEi.legOOB_legPEi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBLegPEi.deep _root_.BluetoothLowEnergyPairing_LegOOBLegPEi.legOOB_legPEi_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegOOBLegPEi.legOOB_legPEi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegPEi.legOOB_legPEi_auth_resp.holds via BluetoothLowEnergyPairing_LegOOBLegPEi.legOOB_legPEi_auth_resp_proof

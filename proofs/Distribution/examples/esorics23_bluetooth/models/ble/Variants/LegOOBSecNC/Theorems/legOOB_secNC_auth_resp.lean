import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecNC.BluetoothBleLegOOBSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBSecNC.legOOB_secNC_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegOOBSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecNC.legOOB_secNC_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBSecNC.deep _root_.BluetoothLowEnergyPairing_LegOOBSecNC.legOOB_secNC_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegOOBSecNC.legOOB_secNC_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecNC.legOOB_secNC_auth_resp.holds via BluetoothLowEnergyPairing_LegOOBSecNC.legOOB_secNC_auth_resp_proof

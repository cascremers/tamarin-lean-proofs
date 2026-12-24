import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegOOB.BluetoothBleSecJWLegOOBSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecJWLegOOB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegOOB.secJW_legOOB_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWLegOOB.deep _root_.BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegOOB.secJW_legOOB_auth_resp.holds via BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_auth_resp_proof

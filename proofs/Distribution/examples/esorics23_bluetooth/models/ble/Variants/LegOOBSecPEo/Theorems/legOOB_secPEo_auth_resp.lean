import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecPEo.BluetoothBleLegOOBSecPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBSecPEo.legOOB_secPEo_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegOOBSecPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecPEo.legOOB_secPEo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBSecPEo.deep _root_.BluetoothLowEnergyPairing_LegOOBSecPEo.legOOB_secPEo_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegOOBSecPEo.legOOB_secPEo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecPEo.legOOB_secPEo_auth_resp.holds via BluetoothLowEnergyPairing_LegOOBSecPEo.legOOB_secPEo_auth_resp_proof

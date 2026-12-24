import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecPEi.BluetoothBleLegOOBSecPEiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBSecPEi.legOOB_secPEi_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegOOBSecPEi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecPEi.legOOB_secPEi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBSecPEi.deep _root_.BluetoothLowEnergyPairing_LegOOBSecPEi.legOOB_secPEi_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegOOBSecPEi.legOOB_secPEi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecPEi.legOOB_secPEi_auth_resp.holds via BluetoothLowEnergyPairing_LegOOBSecPEi.legOOB_secPEi_auth_resp_proof

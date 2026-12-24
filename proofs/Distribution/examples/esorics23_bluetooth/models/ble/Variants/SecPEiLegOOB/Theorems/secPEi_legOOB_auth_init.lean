import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiLegOOB.BluetoothBleSecPEiLegOOBSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEiLegOOB.secPEi_legOOB_auth_init` of `examples/esorics23-bluetooth/models/ble+SecPEiLegOOB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiLegOOB.secPEi_legOOB_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEiLegOOB.deep _root_.BluetoothLowEnergyPairing_SecPEiLegOOB.secPEi_legOOB_auth_init.deep :=
  BluetoothLowEnergyPairing_SecPEiLegOOB.secPEi_legOOB_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiLegOOB.secPEi_legOOB_auth_init.holds via BluetoothLowEnergyPairing_SecPEiLegOOB.secPEi_legOOB_auth_init_proof

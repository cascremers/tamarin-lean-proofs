import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecNC.BluetoothBleLegPEoSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEoSecNC.legPEo_secNC_auth_init` of `examples/esorics23-bluetooth/models/ble+LegPEoSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecNC.legPEo_secNC_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEoSecNC.deep _root_.BluetoothLowEnergyPairing_LegPEoSecNC.legPEo_secNC_auth_init.deep :=
  BluetoothLowEnergyPairing_LegPEoSecNC.legPEo_secNC_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecNC.legPEo_secNC_auth_init.holds via BluetoothLowEnergyPairing_LegPEoSecNC.legPEo_secNC_auth_init_proof

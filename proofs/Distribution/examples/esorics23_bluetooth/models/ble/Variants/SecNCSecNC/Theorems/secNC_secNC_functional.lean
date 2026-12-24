import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecNC.Replay.secNC_secNC_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCSecNC.secNC_secNC_functional` of `examples/esorics23-bluetooth/models/ble+SecNCSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecNC.secNC_secNC_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCSecNC.deep _root_.BluetoothLowEnergyPairing_SecNCSecNC.secNC_secNC_functional.deep :=
  BluetoothLowEnergyPairing_SecNCSecNC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecNC.secNC_secNC_functional.holds via BluetoothLowEnergyPairing_SecNCSecNC.Replay.proof

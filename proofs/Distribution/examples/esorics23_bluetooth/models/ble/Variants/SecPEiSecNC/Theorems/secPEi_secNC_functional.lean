import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiSecNC.BluetoothBleSecPEiSecNCFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEiSecNC.secPEi_secNC_functional` of `examples/esorics23-bluetooth/models/ble+SecPEiSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiSecNC.secPEi_secNC_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEiSecNC.deep _root_.BluetoothLowEnergyPairing_SecPEiSecNC.secPEi_secNC_functional.deep :=
  BluetoothLowEnergyPairing_SecPEiSecNC.secPEi_secNC_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiSecNC.secPEi_secNC_functional.holds via BluetoothLowEnergyPairing_SecPEiSecNC.secPEi_secNC_functional_proof

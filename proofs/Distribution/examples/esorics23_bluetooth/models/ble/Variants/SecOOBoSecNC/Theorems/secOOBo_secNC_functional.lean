import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecNC.BluetoothBleSecOOBoSecNCFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBoSecNC.secOOBo_secNC_functional` of `examples/esorics23-bluetooth/models/ble+SecOOBoSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBoSecNC.secOOBo_secNC_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBoSecNC.deep _root_.BluetoothLowEnergyPairing_SecOOBoSecNC.secOOBo_secNC_functional.deep :=
  BluetoothLowEnergyPairing_SecOOBoSecNC.secOOBo_secNC_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBoSecNC.secOOBo_secNC_functional.fails via BluetoothLowEnergyPairing_SecOOBoSecNC.secOOBo_secNC_functional_refutation

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecNC.BluetoothBleLegJWSecNCFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_functional` of `examples/esorics23-bluetooth/models/ble+LegJWSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecNC.legJW_secNC_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecNC.deep _root_.BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_functional.deep :=
  BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecNC.legJW_secNC_functional.fails via BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_functional_refutation

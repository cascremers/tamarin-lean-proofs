import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecPEo.BluetoothBleLegJWSecPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecPEo.legJW_secPEo_functional` of `examples/esorics23-bluetooth/models/ble+LegJWSecPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEo.legJW_secPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecPEo.deep _root_.BluetoothLowEnergyPairing_LegJWSecPEo.legJW_secPEo_functional.deep :=
  BluetoothLowEnergyPairing_LegJWSecPEo.legJW_secPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEo.legJW_secPEo_functional.fails via BluetoothLowEnergyPairing_LegJWSecPEo.legJW_secPEo_functional_refutation

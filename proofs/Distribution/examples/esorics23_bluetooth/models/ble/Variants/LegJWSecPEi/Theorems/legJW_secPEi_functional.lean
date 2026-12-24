import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecPEi.BluetoothBleLegJWSecPEiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_functional` of `examples/esorics23-bluetooth/models/ble+LegJWSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEi.legJW_secPEi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecPEi.deep _root_.BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_functional.deep :=
  BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEi.legJW_secPEi_functional.fails via BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_functional_refutation

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecPEio.BluetoothBleLegJWSecPEioFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_functional` of `examples/esorics23-bluetooth/models/ble+LegJWSecPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEio.legJW_secPEio_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecPEio.deep _root_.BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_functional.deep :=
  BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEio.legJW_secPEio_functional.fails via BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_functional_refutation

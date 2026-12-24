import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioLegJW.BluetoothBleSecPEioLegJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEioLegJW.secPEio_legJW_functional` of `examples/esorics23-bluetooth/models/ble+SecPEioLegJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioLegJW.secPEio_legJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEioLegJW.deep _root_.BluetoothLowEnergyPairing_SecPEioLegJW.secPEio_legJW_functional.deep :=
  BluetoothLowEnergyPairing_SecPEioLegJW.secPEio_legJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioLegJW.secPEio_legJW_functional.fails via BluetoothLowEnergyPairing_SecPEioLegJW.secPEio_legJW_functional_refutation

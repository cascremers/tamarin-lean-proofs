import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiLegJW.BluetoothBleSecPEiLegJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEiLegJW.secPEi_legJW_functional` of `examples/esorics23-bluetooth/models/ble+SecPEiLegJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiLegJW.secPEi_legJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEiLegJW.deep _root_.BluetoothLowEnergyPairing_SecPEiLegJW.secPEi_legJW_functional.deep :=
  BluetoothLowEnergyPairing_SecPEiLegJW.secPEi_legJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiLegJW.secPEi_legJW_functional.fails via BluetoothLowEnergyPairing_SecPEiLegJW.secPEi_legJW_functional_refutation

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegPEo.BluetoothBleSecJWLegPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWLegPEo.secJW_legPEo_functional` of `examples/esorics23-bluetooth/models/ble+SecJWLegPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEo.secJW_legPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWLegPEo.deep _root_.BluetoothLowEnergyPairing_SecJWLegPEo.secJW_legPEo_functional.deep :=
  BluetoothLowEnergyPairing_SecJWLegPEo.secJW_legPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEo.secJW_legPEo_functional.fails via BluetoothLowEnergyPairing_SecJWLegPEo.secJW_legPEo_functional_refutation

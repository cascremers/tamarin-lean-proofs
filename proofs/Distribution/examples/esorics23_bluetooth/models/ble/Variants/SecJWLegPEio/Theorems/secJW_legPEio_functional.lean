import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegPEio.BluetoothBleSecJWLegPEioFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWLegPEio.secJW_legPEio_functional` of `examples/esorics23-bluetooth/models/ble+SecJWLegPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEio.secJW_legPEio_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWLegPEio.deep _root_.BluetoothLowEnergyPairing_SecJWLegPEio.secJW_legPEio_functional.deep :=
  BluetoothLowEnergyPairing_SecJWLegPEio.secJW_legPEio_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEio.secJW_legPEio_functional.fails via BluetoothLowEnergyPairing_SecJWLegPEio.secJW_legPEio_functional_refutation

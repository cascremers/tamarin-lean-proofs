import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegPEi.BluetoothBleSecJWLegPEiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWLegPEi.secJW_legPEi_functional` of `examples/esorics23-bluetooth/models/ble+SecJWLegPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEi.secJW_legPEi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWLegPEi.deep _root_.BluetoothLowEnergyPairing_SecJWLegPEi.secJW_legPEi_functional.deep :=
  BluetoothLowEnergyPairing_SecJWLegPEi.secJW_legPEi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegPEi.secJW_legPEi_functional.fails via BluetoothLowEnergyPairing_SecJWLegPEi.secJW_legPEi_functional_refutation

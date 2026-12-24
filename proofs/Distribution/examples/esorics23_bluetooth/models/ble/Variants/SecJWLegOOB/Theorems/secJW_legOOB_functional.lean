import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegOOB.BluetoothBleSecJWLegOOBFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_functional` of `examples/esorics23-bluetooth/models/ble+SecJWLegOOB.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegOOB.secJW_legOOB_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWLegOOB.deep _root_.BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_functional.deep :=
  BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWLegOOB.secJW_legOOB_functional.fails via BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_functional_refutation

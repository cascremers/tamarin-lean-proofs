import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegOOB.BluetoothBleSecNCLegOOBFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCLegOOB.secNC_legOOB_functional` of `examples/esorics23-bluetooth/models/ble+SecNCLegOOB.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegOOB.secNC_legOOB_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCLegOOB.deep _root_.BluetoothLowEnergyPairing_SecNCLegOOB.secNC_legOOB_functional.deep :=
  BluetoothLowEnergyPairing_SecNCLegOOB.secNC_legOOB_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegOOB.secNC_legOOB_functional.fails via BluetoothLowEnergyPairing_SecNCLegOOB.secNC_legOOB_functional_refutation

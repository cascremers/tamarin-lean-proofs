import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoLegOOB.BluetoothBleSecPEoLegOOBFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEoLegOOB.secPEo_legOOB_functional` of `examples/esorics23-bluetooth/models/ble+SecPEoLegOOB.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoLegOOB.secPEo_legOOB_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEoLegOOB.deep _root_.BluetoothLowEnergyPairing_SecPEoLegOOB.secPEo_legOOB_functional.deep :=
  BluetoothLowEnergyPairing_SecPEoLegOOB.secPEo_legOOB_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoLegOOB.secPEo_legOOB_functional.fails via BluetoothLowEnergyPairing_SecPEoLegOOB.secPEo_legOOB_functional_refutation

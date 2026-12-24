import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiLegOOB.BluetoothBleSecPEiLegOOBFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEiLegOOB.secPEi_legOOB_functional` of `examples/esorics23-bluetooth/models/ble+SecPEiLegOOB.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiLegOOB.secPEi_legOOB_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEiLegOOB.deep _root_.BluetoothLowEnergyPairing_SecPEiLegOOB.secPEi_legOOB_functional.deep :=
  BluetoothLowEnergyPairing_SecPEiLegOOB.secPEi_legOOB_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiLegOOB.secPEi_legOOB_functional.fails via BluetoothLowEnergyPairing_SecPEiLegOOB.secPEi_legOOB_functional_refutation

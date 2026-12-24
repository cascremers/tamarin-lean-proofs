import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiLegOOB.BluetoothBleLegPEiLegOOBFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEiLegOOB.legPEi_legOOB_functional` of `examples/esorics23-bluetooth/models/ble+LegPEiLegOOB.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiLegOOB.legPEi_legOOB_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEiLegOOB.deep _root_.BluetoothLowEnergyPairing_LegPEiLegOOB.legPEi_legOOB_functional.deep :=
  BluetoothLowEnergyPairing_LegPEiLegOOB.legPEi_legOOB_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiLegOOB.legPEi_legOOB_functional.fails via BluetoothLowEnergyPairing_LegPEiLegOOB.legPEi_legOOB_functional_refutation

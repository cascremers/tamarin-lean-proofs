import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegOOB.BluetoothBleLegPEoLegOOBFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEoLegOOB.legPEo_legOOB_functional` of `examples/esorics23-bluetooth/models/ble+LegPEoLegOOB.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoLegOOB.legPEo_legOOB_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEoLegOOB.deep _root_.BluetoothLowEnergyPairing_LegPEoLegOOB.legPEo_legOOB_functional.deep :=
  BluetoothLowEnergyPairing_LegPEoLegOOB.legPEo_legOOB_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoLegOOB.legPEo_legOOB_functional.fails via BluetoothLowEnergyPairing_LegPEoLegOOB.legPEo_legOOB_functional_refutation

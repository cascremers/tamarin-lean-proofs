import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegPEo.BluetoothBleLegOOBLegPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBLegPEo.legOOB_legPEo_functional` of `examples/esorics23-bluetooth/models/ble+LegOOBLegPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegPEo.legOOB_legPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBLegPEo.deep _root_.BluetoothLowEnergyPairing_LegOOBLegPEo.legOOB_legPEo_functional.deep :=
  BluetoothLowEnergyPairing_LegOOBLegPEo.legOOB_legPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegPEo.legOOB_legPEo_functional.fails via BluetoothLowEnergyPairing_LegOOBLegPEo.legOOB_legPEo_functional_refutation

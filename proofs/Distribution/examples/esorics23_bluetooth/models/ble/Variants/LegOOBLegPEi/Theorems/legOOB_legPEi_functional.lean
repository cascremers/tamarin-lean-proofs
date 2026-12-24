import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegPEi.BluetoothBleLegOOBLegPEiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBLegPEi.legOOB_legPEi_functional` of `examples/esorics23-bluetooth/models/ble+LegOOBLegPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegPEi.legOOB_legPEi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBLegPEi.deep _root_.BluetoothLowEnergyPairing_LegOOBLegPEi.legOOB_legPEi_functional.deep :=
  BluetoothLowEnergyPairing_LegOOBLegPEi.legOOB_legPEi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegPEi.legOOB_legPEi_functional.fails via BluetoothLowEnergyPairing_LegOOBLegPEi.legOOB_legPEi_functional_refutation

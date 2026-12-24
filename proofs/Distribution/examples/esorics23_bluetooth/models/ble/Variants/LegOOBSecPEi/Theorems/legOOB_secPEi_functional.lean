import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecPEi.BluetoothBleLegOOBSecPEiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBSecPEi.legOOB_secPEi_functional` of `examples/esorics23-bluetooth/models/ble+LegOOBSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecPEi.legOOB_secPEi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBSecPEi.deep _root_.BluetoothLowEnergyPairing_LegOOBSecPEi.legOOB_secPEi_functional.deep :=
  BluetoothLowEnergyPairing_LegOOBSecPEi.legOOB_secPEi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecPEi.legOOB_secPEi_functional.fails via BluetoothLowEnergyPairing_LegOOBSecPEi.legOOB_secPEi_functional_refutation

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecJW.BluetoothBleLegOOBSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBSecJW.legOOB_secJW_functional` of `examples/esorics23-bluetooth/models/ble+LegOOBSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecJW.legOOB_secJW_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBSecJW.deep _root_.BluetoothLowEnergyPairing_LegOOBSecJW.legOOB_secJW_functional.deep :=
  BluetoothLowEnergyPairing_LegOOBSecJW.legOOB_secJW_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBSecJW.legOOB_secJW_functional.holds via BluetoothLowEnergyPairing_LegOOBSecJW.legOOB_secJW_functional_proof

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegJW.BluetoothBleLegOOBLegJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBLegJW.legOOB_legJW_functional` of `examples/esorics23-bluetooth/models/ble+LegOOBLegJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegJW.legOOB_legJW_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBLegJW.deep _root_.BluetoothLowEnergyPairing_LegOOBLegJW.legOOB_legJW_functional.deep :=
  BluetoothLowEnergyPairing_LegOOBLegJW.legOOB_legJW_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegJW.legOOB_legJW_functional.holds via BluetoothLowEnergyPairing_LegOOBLegJW.legOOB_legJW_functional_proof

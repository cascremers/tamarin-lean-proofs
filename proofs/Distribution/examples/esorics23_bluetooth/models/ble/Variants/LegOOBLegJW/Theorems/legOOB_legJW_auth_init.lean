import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegJW.BluetoothBleLegOOBLegJWAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegOOBLegJW.legOOB_legJW_auth_init` of `examples/esorics23-bluetooth/models/ble+LegOOBLegJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegJW.legOOB_legJW_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegOOBLegJW.deep _root_.BluetoothLowEnergyPairing_LegOOBLegJW.legOOB_legJW_auth_init.deep :=
  BluetoothLowEnergyPairing_LegOOBLegJW.legOOB_legJW_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegOOBLegJW.legOOB_legJW_auth_init.fails via BluetoothLowEnergyPairing_LegOOBLegJW.legOOB_legJW_auth_init_refutation

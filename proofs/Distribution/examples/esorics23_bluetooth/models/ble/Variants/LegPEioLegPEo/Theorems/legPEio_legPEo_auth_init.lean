import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioLegPEo.BluetoothBleLegPEioLegPEoAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEioLegPEo.legPEio_legPEo_auth_init` of `examples/esorics23-bluetooth/models/ble+LegPEioLegPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioLegPEo.legPEio_legPEo_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEioLegPEo.deep _root_.BluetoothLowEnergyPairing_LegPEioLegPEo.legPEio_legPEo_auth_init.deep :=
  BluetoothLowEnergyPairing_LegPEioLegPEo.legPEio_legPEo_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioLegPEo.legPEio_legPEo_auth_init.fails via BluetoothLowEnergyPairing_LegPEioLegPEo.legPEio_legPEo_auth_init_refutation

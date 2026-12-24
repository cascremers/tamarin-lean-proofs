import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioLegPEi.BluetoothBleLegPEioLegPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEioLegPEi.legPEio_legPEi_auth_init` of `examples/esorics23-bluetooth/models/ble+LegPEioLegPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioLegPEi.legPEio_legPEi_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEioLegPEi.deep _root_.BluetoothLowEnergyPairing_LegPEioLegPEi.legPEio_legPEi_auth_init.deep :=
  BluetoothLowEnergyPairing_LegPEioLegPEi.legPEio_legPEi_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioLegPEi.legPEio_legPEi_auth_init.fails via BluetoothLowEnergyPairing_LegPEioLegPEi.legPEio_legPEi_auth_init_refutation

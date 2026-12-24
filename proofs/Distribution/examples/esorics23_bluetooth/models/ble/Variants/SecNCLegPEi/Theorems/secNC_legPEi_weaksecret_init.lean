import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegPEi.BluetoothBleSecNCLegPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCLegPEi.secNC_legPEi_weaksecret_init` of `examples/esorics23-bluetooth/models/ble+SecNCLegPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegPEi.secNC_legPEi_weaksecret_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCLegPEi.deep _root_.BluetoothLowEnergyPairing_SecNCLegPEi.secNC_legPEi_weaksecret_init.deep :=
  BluetoothLowEnergyPairing_SecNCLegPEi.secNC_legPEi_weaksecret_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegPEi.secNC_legPEi_weaksecret_init.fails via BluetoothLowEnergyPairing_SecNCLegPEi.secNC_legPEi_weaksecret_init_refutation

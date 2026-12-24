import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecNC.BluetoothBleLegJWSecNCAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_weaksecret_init` of `examples/esorics23-bluetooth/models/ble+LegJWSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecNC.legJW_secNC_weaksecret_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecNC.deep _root_.BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_weaksecret_init.deep :=
  BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_weaksecret_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecNC.legJW_secNC_weaksecret_init.fails via BluetoothLowEnergyPairing_LegJWSecNC.legJW_secNC_weaksecret_init_refutation

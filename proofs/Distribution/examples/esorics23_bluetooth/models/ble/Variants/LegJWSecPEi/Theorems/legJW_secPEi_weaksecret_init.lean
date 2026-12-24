import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecPEi.BluetoothBleLegJWSecPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_weaksecret_init` of `examples/esorics23-bluetooth/models/ble+LegJWSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEi.legJW_secPEi_weaksecret_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecPEi.deep _root_.BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_weaksecret_init.deep :=
  BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_weaksecret_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEi.legJW_secPEi_weaksecret_init.fails via BluetoothLowEnergyPairing_LegJWSecPEi.legJW_secPEi_weaksecret_init_refutation

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecPEio.BluetoothBleLegJWSecPEioAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_auth_init` of `examples/esorics23-bluetooth/models/ble+LegJWSecPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEio.legJW_secPEio_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecPEio.deep _root_.BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_auth_init.deep :=
  BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecPEio.legJW_secPEio_auth_init.fails via BluetoothLowEnergyPairing_LegJWSecPEio.legJW_secPEio_auth_init_refutation

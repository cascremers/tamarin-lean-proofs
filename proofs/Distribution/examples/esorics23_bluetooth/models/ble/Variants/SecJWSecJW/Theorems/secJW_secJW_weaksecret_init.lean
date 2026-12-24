import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecJW.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_weaksecret_init` of `examples/esorics23-bluetooth/models/ble+SecJWSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecJW.secJW_secJW_weaksecret_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecJWSecJW.deep _root_.BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_weaksecret_init.deep :=
  BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_weaksecret_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecJWSecJW.secJW_secJW_weaksecret_init.fails via BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_weaksecret_init_refutation

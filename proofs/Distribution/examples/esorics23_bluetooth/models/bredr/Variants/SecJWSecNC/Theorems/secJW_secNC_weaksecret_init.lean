import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecNC.BluetoothBredrSecJWSecNCAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecNC.secJW_secNC_weaksecret_init` of `examples/esorics23-bluetooth/models/bredr+SecJWSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecNC.secJW_secNC_weaksecret_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecNC.deep _root_.BluetoothClassicPairing_SecJWSecNC.secJW_secNC_weaksecret_init.deep :=
  BluetoothClassicPairing_SecJWSecNC.secJW_secNC_weaksecret_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecNC.secJW_secNC_weaksecret_init.fails via BluetoothClassicPairing_SecJWSecNC.secJW_secNC_weaksecret_init_refutation

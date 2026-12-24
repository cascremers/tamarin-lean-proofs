import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecPEi.BluetoothBredrSecJWSecPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_weaksecret_init` of `examples/esorics23-bluetooth/models/bredr+SecJWSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEi.secJW_secPEi_weaksecret_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecPEi.deep _root_.BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_weaksecret_init.deep :=
  BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_weaksecret_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEi.secJW_secPEi_weaksecret_init.fails via BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_weaksecret_init_refutation

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiSecPEi.BluetoothBredrSecPEiSecPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEiSecPEi.secPEi_secPEi_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecPEiSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecPEi.secPEi_secPEi_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEiSecPEi.deep _root_.BluetoothClassicPairing_SecPEiSecPEi.secPEi_secPEi_auth_init.deep :=
  BluetoothClassicPairing_SecPEiSecPEi.secPEi_secPEi_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecPEi.secPEi_secPEi_auth_init.fails via BluetoothClassicPairing_SecPEiSecPEi.secPEi_secPEi_auth_init_refutation

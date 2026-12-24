import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecPEi.BluetoothBredrSecPEoSecPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEoSecPEi.secPEo_secPEi_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecPEoSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecPEi.secPEo_secPEi_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEoSecPEi.deep _root_.BluetoothClassicPairing_SecPEoSecPEi.secPEo_secPEi_auth_init.deep :=
  BluetoothClassicPairing_SecPEoSecPEi.secPEo_secPEi_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecPEi.secPEo_secPEi_auth_init.fails via BluetoothClassicPairing_SecPEoSecPEi.secPEo_secPEi_auth_init_refutation

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecPEio.BluetoothBredrSecPEoSecPEioAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEoSecPEio.secPEo_secPEio_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecPEoSecPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecPEio.secPEo_secPEio_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEoSecPEio.deep _root_.BluetoothClassicPairing_SecPEoSecPEio.secPEo_secPEio_auth_init.deep :=
  BluetoothClassicPairing_SecPEoSecPEio.secPEo_secPEio_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecPEio.secPEo_secPEio_auth_init.fails via BluetoothClassicPairing_SecPEoSecPEio.secPEo_secPEio_auth_init_refutation

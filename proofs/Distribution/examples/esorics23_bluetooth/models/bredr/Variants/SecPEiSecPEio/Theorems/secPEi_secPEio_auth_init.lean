import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiSecPEio.BluetoothBredrSecPEiSecPEioAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEiSecPEio.secPEi_secPEio_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecPEiSecPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecPEio.secPEi_secPEio_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEiSecPEio.deep _root_.BluetoothClassicPairing_SecPEiSecPEio.secPEi_secPEio_auth_init.deep :=
  BluetoothClassicPairing_SecPEiSecPEio.secPEi_secPEio_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecPEio.secPEi_secPEio_auth_init.fails via BluetoothClassicPairing_SecPEiSecPEio.secPEi_secPEio_auth_init_refutation

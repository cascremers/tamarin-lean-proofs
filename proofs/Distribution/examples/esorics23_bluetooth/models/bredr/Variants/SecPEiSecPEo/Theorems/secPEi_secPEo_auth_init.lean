import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiSecPEo.BluetoothBredrSecPEiSecPEoAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEiSecPEo.secPEi_secPEo_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecPEiSecPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecPEo.secPEi_secPEo_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEiSecPEo.deep _root_.BluetoothClassicPairing_SecPEiSecPEo.secPEi_secPEo_auth_init.deep :=
  BluetoothClassicPairing_SecPEiSecPEo.secPEi_secPEo_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecPEo.secPEi_secPEo_auth_init.fails via BluetoothClassicPairing_SecPEiSecPEo.secPEi_secPEo_auth_init_refutation

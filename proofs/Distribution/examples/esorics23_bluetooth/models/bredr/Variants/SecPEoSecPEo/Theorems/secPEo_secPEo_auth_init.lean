import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecPEo.BluetoothBredrSecPEoSecPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEoSecPEo.secPEo_secPEo_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecPEoSecPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecPEo.secPEo_secPEo_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEoSecPEo.deep _root_.BluetoothClassicPairing_SecPEoSecPEo.secPEo_secPEo_auth_init.deep :=
  BluetoothClassicPairing_SecPEoSecPEo.secPEo_secPEo_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecPEo.secPEo_secPEo_auth_init.holds via BluetoothClassicPairing_SecPEoSecPEo.secPEo_secPEo_auth_init_proof

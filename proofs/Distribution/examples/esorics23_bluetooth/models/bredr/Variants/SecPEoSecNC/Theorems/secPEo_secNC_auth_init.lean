import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecNC.BluetoothBredrSecPEoSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEoSecNC.secPEo_secNC_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecPEoSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecNC.secPEo_secNC_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEoSecNC.deep _root_.BluetoothClassicPairing_SecPEoSecNC.secPEo_secNC_auth_init.deep :=
  BluetoothClassicPairing_SecPEoSecNC.secPEo_secNC_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecNC.secPEo_secNC_auth_init.holds via BluetoothClassicPairing_SecPEoSecNC.secPEo_secNC_auth_init_proof

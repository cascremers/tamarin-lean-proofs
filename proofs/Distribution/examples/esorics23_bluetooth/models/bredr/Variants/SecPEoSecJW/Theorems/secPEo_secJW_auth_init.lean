import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecJW.BluetoothBredrSecPEoSecJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecPEoSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecJW.secPEo_secJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEoSecJW.deep _root_.BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_auth_init.deep :=
  BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecJW.secPEo_secJW_auth_init.holds via BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_auth_init_proof

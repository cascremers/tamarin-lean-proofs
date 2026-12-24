import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiSecJW.BluetoothBredrSecPEiSecJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEiSecJW.secPEi_secJW_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecPEiSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecJW.secPEi_secJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEiSecJW.deep _root_.BluetoothClassicPairing_SecPEiSecJW.secPEi_secJW_auth_init.deep :=
  BluetoothClassicPairing_SecPEiSecJW.secPEi_secJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecJW.secPEi_secJW_auth_init.holds via BluetoothClassicPairing_SecPEiSecJW.secPEi_secJW_auth_init_proof

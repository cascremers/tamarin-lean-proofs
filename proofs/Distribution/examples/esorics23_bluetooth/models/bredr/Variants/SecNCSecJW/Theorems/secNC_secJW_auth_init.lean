import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecJW.BluetoothBredrSecNCSecJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecJW.secNC_secJW_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecNCSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecJW.secNC_secJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecJW.deep _root_.BluetoothClassicPairing_SecNCSecJW.secNC_secJW_auth_init.deep :=
  BluetoothClassicPairing_SecNCSecJW.secNC_secJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecJW.secNC_secJW_auth_init.holds via BluetoothClassicPairing_SecNCSecJW.secNC_secJW_auth_init_proof

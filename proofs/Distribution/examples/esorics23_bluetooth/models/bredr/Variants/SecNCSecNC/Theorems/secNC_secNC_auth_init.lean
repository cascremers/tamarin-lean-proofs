import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecNC.BluetoothBredrSecNCSecNCAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecNC.secNC_secNC_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecNCSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecNC.secNC_secNC_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecNC.deep _root_.BluetoothClassicPairing_SecNCSecNC.secNC_secNC_auth_init.deep :=
  BluetoothClassicPairing_SecNCSecNC.secNC_secNC_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecNC.secNC_secNC_auth_init.holds via BluetoothClassicPairing_SecNCSecNC.secNC_secNC_auth_init_proof

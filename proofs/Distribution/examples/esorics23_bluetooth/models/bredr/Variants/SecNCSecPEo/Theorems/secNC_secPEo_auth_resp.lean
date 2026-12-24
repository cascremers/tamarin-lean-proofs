import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecPEo.BluetoothBredrSecNCSecPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecPEo.secNC_secPEo_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecNCSecPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecPEo.secNC_secPEo_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecPEo.deep _root_.BluetoothClassicPairing_SecNCSecPEo.secNC_secPEo_auth_resp.deep :=
  BluetoothClassicPairing_SecNCSecPEo.secNC_secPEo_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecPEo.secNC_secPEo_auth_resp.holds via BluetoothClassicPairing_SecNCSecPEo.secNC_secPEo_auth_resp_proof

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecOOBi.BluetoothBredrSecNCSecOOBiSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecOOBi.secNC_secOOBi_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecNCSecOOBi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecOOBi.secNC_secOOBi_auth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecOOBi.deep _root_.BluetoothClassicPairing_SecNCSecOOBi.secNC_secOOBi_auth_resp.deep :=
  BluetoothClassicPairing_SecNCSecOOBi.secNC_secOOBi_auth_resp_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecOOBi.secNC_secOOBi_auth_resp.holds via BluetoothClassicPairing_SecNCSecOOBi.secNC_secOOBi_auth_resp_proof

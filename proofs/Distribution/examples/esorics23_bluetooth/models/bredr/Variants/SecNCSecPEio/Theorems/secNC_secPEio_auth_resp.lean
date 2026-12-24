import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecPEio.BluetoothBredrSecNCSecPEioAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecPEio.secNC_secPEio_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecNCSecPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecPEio.secNC_secPEio_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecPEio.deep _root_.BluetoothClassicPairing_SecNCSecPEio.secNC_secPEio_auth_resp.deep :=
  BluetoothClassicPairing_SecNCSecPEio.secNC_secPEio_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecPEio.secNC_secPEio_auth_resp.fails via BluetoothClassicPairing_SecNCSecPEio.secNC_secPEio_auth_resp_refutation

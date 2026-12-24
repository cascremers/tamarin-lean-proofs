import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiSecNC.BluetoothBredrSecPEiSecNCAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEiSecNC.secPEi_secNC_weaksecret_resp` of `examples/esorics23-bluetooth/models/bredr+SecPEiSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecNC.secPEi_secNC_weaksecret_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEiSecNC.deep _root_.BluetoothClassicPairing_SecPEiSecNC.secPEi_secNC_weaksecret_resp.deep :=
  BluetoothClassicPairing_SecPEiSecNC.secPEi_secNC_weaksecret_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecNC.secPEi_secNC_weaksecret_resp.fails via BluetoothClassicPairing_SecPEiSecNC.secPEi_secNC_weaksecret_resp_refutation

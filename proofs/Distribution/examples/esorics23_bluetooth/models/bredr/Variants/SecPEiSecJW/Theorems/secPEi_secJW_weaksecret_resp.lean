import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiSecJW.BluetoothBredrSecPEiSecJWAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEiSecJW.secPEi_secJW_weaksecret_resp` of `examples/esorics23-bluetooth/models/bredr+SecPEiSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecJW.secPEi_secJW_weaksecret_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEiSecJW.deep _root_.BluetoothClassicPairing_SecPEiSecJW.secPEi_secJW_weaksecret_resp.deep :=
  BluetoothClassicPairing_SecPEiSecJW.secPEi_secJW_weaksecret_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecJW.secPEi_secJW_weaksecret_resp.fails via BluetoothClassicPairing_SecPEiSecJW.secPEi_secJW_weaksecret_resp_refutation

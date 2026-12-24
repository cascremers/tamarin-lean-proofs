import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecJW.BluetoothBredrSecPEoSecJWAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_weaksecret_resp` of `examples/esorics23-bluetooth/models/bredr+SecPEoSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecJW.secPEo_secJW_weaksecret_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEoSecJW.deep _root_.BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_weaksecret_resp.deep :=
  BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_weaksecret_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecJW.secPEo_secJW_weaksecret_resp.fails via BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_weaksecret_resp_refutation

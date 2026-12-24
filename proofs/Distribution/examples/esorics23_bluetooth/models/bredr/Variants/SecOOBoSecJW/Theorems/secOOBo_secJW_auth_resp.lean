import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecJW.BluetoothBredrSecOOBoSecJWAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecOOBoSecJW.secOOBo_secJW_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecOOBoSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecJW.secOOBo_secJW_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecOOBoSecJW.deep _root_.BluetoothClassicPairing_SecOOBoSecJW.secOOBo_secJW_auth_resp.deep :=
  BluetoothClassicPairing_SecOOBoSecJW.secOOBo_secJW_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecJW.secOOBo_secJW_auth_resp.fails via BluetoothClassicPairing_SecOOBoSecJW.secOOBo_secJW_auth_resp_refutation

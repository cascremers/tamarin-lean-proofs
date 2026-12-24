import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiSecPEi.BluetoothBredrSecPEiSecPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEiSecPEi.secPEi_secPEi_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecPEiSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecPEi.secPEi_secPEi_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEiSecPEi.deep _root_.BluetoothClassicPairing_SecPEiSecPEi.secPEi_secPEi_auth_resp.deep :=
  BluetoothClassicPairing_SecPEiSecPEi.secPEi_secPEi_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecPEi.secPEi_secPEi_auth_resp.fails via BluetoothClassicPairing_SecPEiSecPEi.secPEi_secPEi_auth_resp_refutation

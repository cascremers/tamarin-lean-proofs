import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEioSecPEo.BluetoothBredrSecPEioSecPEoAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEioSecPEo.secPEio_secPEo_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecPEioSecPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEioSecPEo.secPEio_secPEo_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEioSecPEo.deep _root_.BluetoothClassicPairing_SecPEioSecPEo.secPEio_secPEo_auth_resp.deep :=
  BluetoothClassicPairing_SecPEioSecPEo.secPEio_secPEo_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEioSecPEo.secPEio_secPEo_auth_resp.fails via BluetoothClassicPairing_SecPEioSecPEo.secPEio_secPEo_auth_resp_refutation

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioSecNC.BluetoothBredrLegPINioSecNCAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_auth_resp` of `examples/esorics23-bluetooth/models/bredr+LegPINioSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioSecNC.legPINio_secNC_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINioSecNC.deep _root_.BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_auth_resp.deep :=
  BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioSecNC.legPINio_secNC_auth_resp.fails via BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_auth_resp_refutation

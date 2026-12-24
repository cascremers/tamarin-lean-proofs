import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioSecNC.BluetoothBredrLegPINioSecNCAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_auth_init` of `examples/esorics23-bluetooth/models/bredr+LegPINioSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioSecNC.legPINio_secNC_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINioSecNC.deep _root_.BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_auth_init.deep :=
  BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioSecNC.legPINio_secNC_auth_init.fails via BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_auth_init_refutation

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioLegPINi.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINioLegPINi.legPINio_legPINi_auth_init` of `examples/esorics23-bluetooth/models/bredr+LegPINioLegPINi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioLegPINi.legPINio_legPINi_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINioLegPINi.deep _root_.BluetoothClassicPairing_LegPINioLegPINi.legPINio_legPINi_auth_init.deep :=
  BluetoothClassicPairing_LegPINioLegPINi.legPINio_legPINi_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioLegPINi.legPINio_legPINi_auth_init.fails via BluetoothClassicPairing_LegPINioLegPINi.legPINio_legPINi_auth_init_refutation

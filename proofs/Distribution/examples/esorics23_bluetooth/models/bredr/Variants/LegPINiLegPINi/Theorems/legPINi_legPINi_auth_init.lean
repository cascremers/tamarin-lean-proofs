import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiLegPINi.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINiLegPINi.legPINi_legPINi_auth_init` of `examples/esorics23-bluetooth/models/bredr+LegPINiLegPINi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINi.legPINi_legPINi_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINiLegPINi.deep _root_.BluetoothClassicPairing_LegPINiLegPINi.legPINi_legPINi_auth_init.deep :=
  BluetoothClassicPairing_LegPINiLegPINi.legPINi_legPINi_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINi.legPINi_legPINi_auth_init.fails via BluetoothClassicPairing_LegPINiLegPINi.legPINi_legPINi_auth_init_refutation

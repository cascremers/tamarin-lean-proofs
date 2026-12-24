import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiLegPINo.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_auth_init` of `examples/esorics23-bluetooth/models/bredr+LegPINiLegPINo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINo.legPINi_legPINo_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINiLegPINo.deep _root_.BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_auth_init.deep :=
  BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINo.legPINi_legPINo_auth_init.fails via BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_auth_init_refutation

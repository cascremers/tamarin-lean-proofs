import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoLegPINi.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINoLegPINi.legPINo_legPINi_auth_init` of `examples/esorics23-bluetooth/models/bredr+LegPINoLegPINi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoLegPINi.legPINo_legPINi_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINoLegPINi.deep _root_.BluetoothClassicPairing_LegPINoLegPINi.legPINo_legPINi_auth_init.deep :=
  BluetoothClassicPairing_LegPINoLegPINi.legPINo_legPINi_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoLegPINi.legPINo_legPINi_auth_init.fails via BluetoothClassicPairing_LegPINoLegPINi.legPINo_legPINi_auth_init_refutation

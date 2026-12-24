import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoLegPINi.Replay.legPINo_legPINi_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINoLegPINi.legPINo_legPINi_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINoLegPINi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoLegPINi.legPINo_legPINi_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINoLegPINi.deep _root_.BluetoothClassicPairing_LegPINoLegPINi.legPINo_legPINi_functional.deep :=
  BluetoothClassicPairing_LegPINoLegPINi.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoLegPINi.legPINo_legPINi_functional.holds via BluetoothClassicPairing_LegPINoLegPINi.Replay.proof

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiLegPINi.Replay.legPINi_legPINi_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINiLegPINi.legPINi_legPINi_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINiLegPINi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINi.legPINi_legPINi_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINiLegPINi.deep _root_.BluetoothClassicPairing_LegPINiLegPINi.legPINi_legPINi_functional.deep :=
  BluetoothClassicPairing_LegPINiLegPINi.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINi.legPINi_legPINi_functional.holds via BluetoothClassicPairing_LegPINiLegPINi.Replay.proof

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiLegPINo.Replay.legPINi_legPINo_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINiLegPINo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINo.legPINi_legPINo_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINiLegPINo.deep _root_.BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_functional.deep :=
  BluetoothClassicPairing_LegPINiLegPINo.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINo.legPINi_legPINo_functional.holds via BluetoothClassicPairing_LegPINiLegPINo.Replay.proof

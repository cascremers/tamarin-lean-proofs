import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiLegPINio.Replay.legPINi_legPINio_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINiLegPINio.legPINi_legPINio_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINiLegPINio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINio.legPINi_legPINio_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINiLegPINio.deep _root_.BluetoothClassicPairing_LegPINiLegPINio.legPINi_legPINio_functional.deep :=
  BluetoothClassicPairing_LegPINiLegPINio.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINio.legPINi_legPINio_functional.holds via BluetoothClassicPairing_LegPINiLegPINio.Replay.proof

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioLegPINi.Replay.legPINio_legPINi_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINioLegPINi.legPINio_legPINi_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINioLegPINi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioLegPINi.legPINio_legPINi_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINioLegPINi.deep _root_.BluetoothClassicPairing_LegPINioLegPINi.legPINio_legPINi_functional.deep :=
  BluetoothClassicPairing_LegPINioLegPINi.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioLegPINi.legPINio_legPINi_functional.holds via BluetoothClassicPairing_LegPINioLegPINi.Replay.proof

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioLegPINio.Replay.legPINio_legPINio_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINioLegPINio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioLegPINio.legPINio_legPINio_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINioLegPINio.deep _root_.BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_functional.deep :=
  BluetoothClassicPairing_LegPINioLegPINio.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioLegPINio.legPINio_legPINio_functional.holds via BluetoothClassicPairing_LegPINioLegPINio.Replay.proof

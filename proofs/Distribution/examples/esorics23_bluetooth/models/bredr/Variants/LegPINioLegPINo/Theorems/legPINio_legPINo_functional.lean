import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioLegPINo.Replay.legPINio_legPINo_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINioLegPINo.legPINio_legPINo_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINioLegPINo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioLegPINo.legPINio_legPINo_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINioLegPINo.deep _root_.BluetoothClassicPairing_LegPINioLegPINo.legPINio_legPINo_functional.deep :=
  BluetoothClassicPairing_LegPINioLegPINo.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINioLegPINo.legPINio_legPINo_functional.holds via BluetoothClassicPairing_LegPINioLegPINo.Replay.proof

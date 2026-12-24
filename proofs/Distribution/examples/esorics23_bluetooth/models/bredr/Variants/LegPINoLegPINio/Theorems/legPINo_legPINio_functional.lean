import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoLegPINio.Replay.legPINo_legPINio_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINoLegPINio.legPINo_legPINio_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINoLegPINio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoLegPINio.legPINo_legPINio_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINoLegPINio.deep _root_.BluetoothClassicPairing_LegPINoLegPINio.legPINo_legPINio_functional.deep :=
  BluetoothClassicPairing_LegPINoLegPINio.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoLegPINio.legPINo_legPINio_functional.holds via BluetoothClassicPairing_LegPINoLegPINio.Replay.proof

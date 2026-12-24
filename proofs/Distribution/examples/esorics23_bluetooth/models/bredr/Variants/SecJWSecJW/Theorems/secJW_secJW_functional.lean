import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecJW.Replay.secJW_secJW_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecJW.secJW_secJW_functional` of `examples/esorics23-bluetooth/models/bredr+SecJWSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecJW.secJW_secJW_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecJW.deep _root_.BluetoothClassicPairing_SecJWSecJW.secJW_secJW_functional.deep :=
  BluetoothClassicPairing_SecJWSecJW.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecJW.secJW_secJW_functional.holds via BluetoothClassicPairing_SecJWSecJW.Replay.proof

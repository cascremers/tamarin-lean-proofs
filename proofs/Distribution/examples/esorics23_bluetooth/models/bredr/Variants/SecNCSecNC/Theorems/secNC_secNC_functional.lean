import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecNC.Replay.secNC_secNC_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecNC.secNC_secNC_functional` of `examples/esorics23-bluetooth/models/bredr+SecNCSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecNC.secNC_secNC_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecNC.deep _root_.BluetoothClassicPairing_SecNCSecNC.secNC_secNC_functional.deep :=
  BluetoothClassicPairing_SecNCSecNC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecNC.secNC_secNC_functional.holds via BluetoothClassicPairing_SecNCSecNC.Replay.proof

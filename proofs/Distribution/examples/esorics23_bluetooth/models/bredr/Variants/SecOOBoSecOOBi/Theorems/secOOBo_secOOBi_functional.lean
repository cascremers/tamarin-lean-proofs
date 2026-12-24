import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecOOBi.Replay.secOOBo_secOOBi_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecOOBoSecOOBi.secOOBo_secOOBi_functional` of `examples/esorics23-bluetooth/models/bredr+SecOOBoSecOOBi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecOOBi.secOOBo_secOOBi_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecOOBoSecOOBi.deep _root_.BluetoothClassicPairing_SecOOBoSecOOBi.secOOBo_secOOBi_functional.deep :=
  BluetoothClassicPairing_SecOOBoSecOOBi.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecOOBi.secOOBo_secOOBi_functional.holds via BluetoothClassicPairing_SecOOBoSecOOBi.Replay.proof

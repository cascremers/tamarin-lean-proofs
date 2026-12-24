import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiSecOOBo.Replay.secOOBi_secOOBo_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecOOBiSecOOBo.secOOBi_secOOBo_functional` of `examples/esorics23-bluetooth/models/bredr+SecOOBiSecOOBo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBiSecOOBo.secOOBi_secOOBo_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecOOBiSecOOBo.deep _root_.BluetoothClassicPairing_SecOOBiSecOOBo.secOOBi_secOOBo_functional.deep :=
  BluetoothClassicPairing_SecOOBiSecOOBo.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBiSecOOBo.secOOBi_secOOBo_functional.holds via BluetoothClassicPairing_SecOOBiSecOOBo.Replay.proof

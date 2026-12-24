import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiSecNC.BluetoothBredrSecPEiSecNCFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEiSecNC.secPEi_secNC_functional` of `examples/esorics23-bluetooth/models/bredr+SecPEiSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecNC.secPEi_secNC_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEiSecNC.deep _root_.BluetoothClassicPairing_SecPEiSecNC.secPEi_secNC_functional.deep :=
  BluetoothClassicPairing_SecPEiSecNC.secPEi_secNC_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiSecNC.secPEi_secNC_functional.holds via BluetoothClassicPairing_SecPEiSecNC.secPEi_secNC_functional_proof

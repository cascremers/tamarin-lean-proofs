import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecNC.BluetoothBredrSecPEoSecNCFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEoSecNC.secPEo_secNC_functional` of `examples/esorics23-bluetooth/models/bredr+SecPEoSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecNC.secPEo_secNC_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEoSecNC.deep _root_.BluetoothClassicPairing_SecPEoSecNC.secPEo_secNC_functional.deep :=
  BluetoothClassicPairing_SecPEoSecNC.secPEo_secNC_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecNC.secPEo_secNC_functional.fails via BluetoothClassicPairing_SecPEoSecNC.secPEo_secNC_functional_refutation

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecPEo.BluetoothBredrSecNCSecPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecPEo.secNC_secPEo_functional` of `examples/esorics23-bluetooth/models/bredr+SecNCSecPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecPEo.secNC_secPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecPEo.deep _root_.BluetoothClassicPairing_SecNCSecPEo.secNC_secPEo_functional.deep :=
  BluetoothClassicPairing_SecNCSecPEo.secNC_secPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecPEo.secNC_secPEo_functional.fails via BluetoothClassicPairing_SecNCSecPEo.secNC_secPEo_functional_refutation

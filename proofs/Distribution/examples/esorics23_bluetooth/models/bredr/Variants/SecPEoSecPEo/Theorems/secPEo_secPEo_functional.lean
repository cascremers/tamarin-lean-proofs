import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecPEo.BluetoothBredrSecPEoSecPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEoSecPEo.secPEo_secPEo_functional` of `examples/esorics23-bluetooth/models/bredr+SecPEoSecPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecPEo.secPEo_secPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEoSecPEo.deep _root_.BluetoothClassicPairing_SecPEoSecPEo.secPEo_secPEo_functional.deep :=
  BluetoothClassicPairing_SecPEoSecPEo.secPEo_secPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecPEo.secPEo_secPEo_functional.fails via BluetoothClassicPairing_SecPEoSecPEo.secPEo_secPEo_functional_refutation

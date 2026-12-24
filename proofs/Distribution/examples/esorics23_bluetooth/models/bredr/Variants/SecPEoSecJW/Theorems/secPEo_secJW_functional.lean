import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecJW.BluetoothBredrSecPEoSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_functional` of `examples/esorics23-bluetooth/models/bredr+SecPEoSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecJW.secPEo_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEoSecJW.deep _root_.BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_functional.deep :=
  BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEoSecJW.secPEo_secJW_functional.fails via BluetoothClassicPairing_SecPEoSecJW.secPEo_secJW_functional_refutation

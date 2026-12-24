import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecPEo.BluetoothBredrSecJWSecPEoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecPEo.secJW_secPEo_functional` of `examples/esorics23-bluetooth/models/bredr+SecJWSecPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEo.secJW_secPEo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecPEo.deep _root_.BluetoothClassicPairing_SecJWSecPEo.secJW_secPEo_functional.deep :=
  BluetoothClassicPairing_SecJWSecPEo.secJW_secPEo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEo.secJW_secPEo_functional.fails via BluetoothClassicPairing_SecJWSecPEo.secJW_secPEo_functional_refutation

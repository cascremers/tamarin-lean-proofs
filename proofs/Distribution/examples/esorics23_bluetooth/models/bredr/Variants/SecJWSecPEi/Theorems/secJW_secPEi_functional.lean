import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecPEi.BluetoothBredrSecJWSecPEiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_functional` of `examples/esorics23-bluetooth/models/bredr+SecJWSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEi.secJW_secPEi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecPEi.deep _root_.BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_functional.deep :=
  BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEi.secJW_secPEi_functional.fails via BluetoothClassicPairing_SecJWSecPEi.secJW_secPEi_functional_refutation

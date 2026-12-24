import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecPEio.BluetoothBredrSecJWSecPEioFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecPEio.secJW_secPEio_functional` of `examples/esorics23-bluetooth/models/bredr+SecJWSecPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEio.secJW_secPEio_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecPEio.deep _root_.BluetoothClassicPairing_SecJWSecPEio.secJW_secPEio_functional.deep :=
  BluetoothClassicPairing_SecJWSecPEio.secJW_secPEio_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecPEio.secJW_secPEio_functional.fails via BluetoothClassicPairing_SecJWSecPEio.secJW_secPEio_functional_refutation

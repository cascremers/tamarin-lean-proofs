import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecJW.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWSecJW.secJW_secJW_double_impersonation` of `examples/esorics23-bluetooth/models/bredr+SecJWSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecJW.secJW_secJW_double_impersonation.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWSecJW.deep _root_.BluetoothClassicPairing_SecJWSecJW.secJW_secJW_double_impersonation.deep :=
  BluetoothClassicPairing_SecJWSecJW.secJW_secJW_double_impersonation_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWSecJW.secJW_secJW_double_impersonation.fails via BluetoothClassicPairing_SecJWSecJW.secJW_secJW_double_impersonation_refutation

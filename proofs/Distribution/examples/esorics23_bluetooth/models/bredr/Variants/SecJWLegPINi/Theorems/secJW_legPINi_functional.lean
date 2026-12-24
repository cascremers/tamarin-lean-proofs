import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWLegPINi.BluetoothBredrSecJWLegPINiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecJWLegPINi.secJW_legPINi_functional` of `examples/esorics23-bluetooth/models/bredr+SecJWLegPINi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWLegPINi.secJW_legPINi_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecJWLegPINi.deep _root_.BluetoothClassicPairing_SecJWLegPINi.secJW_legPINi_functional.deep :=
  BluetoothClassicPairing_SecJWLegPINi.secJW_legPINi_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecJWLegPINi.secJW_legPINi_functional.fails via BluetoothClassicPairing_SecJWLegPINi.secJW_legPINi_functional_refutation

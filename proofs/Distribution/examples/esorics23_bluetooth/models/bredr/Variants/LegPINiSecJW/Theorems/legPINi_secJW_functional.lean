import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiSecJW.BluetoothBredrLegPINiSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINiSecJW.legPINi_secJW_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINiSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiSecJW.legPINi_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINiSecJW.deep _root_.BluetoothClassicPairing_LegPINiSecJW.legPINi_secJW_functional.deep :=
  BluetoothClassicPairing_LegPINiSecJW.legPINi_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiSecJW.legPINi_secJW_functional.fails via BluetoothClassicPairing_LegPINiSecJW.legPINi_secJW_functional_refutation

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCLegPINo.BluetoothBredrSecNCLegPINoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCLegPINo.secNC_legPINo_functional` of `examples/esorics23-bluetooth/models/bredr+SecNCLegPINo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCLegPINo.secNC_legPINo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCLegPINo.deep _root_.BluetoothClassicPairing_SecNCLegPINo.secNC_legPINo_functional.deep :=
  BluetoothClassicPairing_SecNCLegPINo.secNC_legPINo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCLegPINo.secNC_legPINo_functional.fails via BluetoothClassicPairing_SecNCLegPINo.secNC_legPINo_functional_refutation

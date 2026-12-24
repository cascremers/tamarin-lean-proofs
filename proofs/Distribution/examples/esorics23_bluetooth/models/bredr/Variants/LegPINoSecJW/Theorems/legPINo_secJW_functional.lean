import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecJW.BluetoothBredrLegPINoSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINoSecJW.legPINo_secJW_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINoSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoSecJW.legPINo_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINoSecJW.deep _root_.BluetoothClassicPairing_LegPINoSecJW.legPINo_secJW_functional.deep :=
  BluetoothClassicPairing_LegPINoSecJW.legPINo_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoSecJW.legPINo_secJW_functional.fails via BluetoothClassicPairing_LegPINoSecJW.legPINo_secJW_functional_refutation

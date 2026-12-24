import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiSecJW.BluetoothBredrSecOOBiSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecOOBiSecJW.secOOBi_secJW_functional` of `examples/esorics23-bluetooth/models/bredr+SecOOBiSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBiSecJW.secOOBi_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecOOBiSecJW.deep _root_.BluetoothClassicPairing_SecOOBiSecJW.secOOBi_secJW_functional.deep :=
  BluetoothClassicPairing_SecOOBiSecJW.secOOBi_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBiSecJW.secOOBi_secJW_functional.fails via BluetoothClassicPairing_SecOOBiSecJW.secOOBi_secJW_functional_refutation

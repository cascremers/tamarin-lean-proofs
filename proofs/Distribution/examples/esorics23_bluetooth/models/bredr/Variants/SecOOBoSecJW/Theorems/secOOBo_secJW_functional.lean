import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecJW.BluetoothBredrSecOOBoSecJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecOOBoSecJW.secOOBo_secJW_functional` of `examples/esorics23-bluetooth/models/bredr+SecOOBoSecJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecJW.secOOBo_secJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecOOBoSecJW.deep _root_.BluetoothClassicPairing_SecOOBoSecJW.secOOBo_secJW_functional.deep :=
  BluetoothClassicPairing_SecOOBoSecJW.secOOBo_secJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecJW.secOOBo_secJW_functional.fails via BluetoothClassicPairing_SecOOBoSecJW.secOOBo_secJW_functional_refutation

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecOOBo.BluetoothBredrSecNCSecOOBoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecOOBo.secNC_secOOBo_functional` of `examples/esorics23-bluetooth/models/bredr+SecNCSecOOBo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecOOBo.secNC_secOOBo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecOOBo.deep _root_.BluetoothClassicPairing_SecNCSecOOBo.secNC_secOOBo_functional.deep :=
  BluetoothClassicPairing_SecNCSecOOBo.secNC_secOOBo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecOOBo.secNC_secOOBo_functional.fails via BluetoothClassicPairing_SecNCSecOOBo.secNC_secOOBo_functional_refutation

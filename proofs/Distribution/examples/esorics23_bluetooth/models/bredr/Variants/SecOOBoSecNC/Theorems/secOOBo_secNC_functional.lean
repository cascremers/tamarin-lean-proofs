import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecNC.BluetoothBredrSecOOBoSecNCFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecOOBoSecNC.secOOBo_secNC_functional` of `examples/esorics23-bluetooth/models/bredr+SecOOBoSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecNC.secOOBo_secNC_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecOOBoSecNC.deep _root_.BluetoothClassicPairing_SecOOBoSecNC.secOOBo_secNC_functional.deep :=
  BluetoothClassicPairing_SecOOBoSecNC.secOOBo_secNC_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBoSecNC.secOOBo_secNC_functional.fails via BluetoothClassicPairing_SecOOBoSecNC.secOOBo_secNC_functional_refutation

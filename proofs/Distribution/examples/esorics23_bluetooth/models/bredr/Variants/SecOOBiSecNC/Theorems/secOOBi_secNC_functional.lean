import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiSecNC.BluetoothBredrSecOOBiSecNCFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecOOBiSecNC.secOOBi_secNC_functional` of `examples/esorics23-bluetooth/models/bredr+SecOOBiSecNC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBiSecNC.secOOBi_secNC_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecOOBiSecNC.deep _root_.BluetoothClassicPairing_SecOOBiSecNC.secOOBi_secNC_functional.deep :=
  BluetoothClassicPairing_SecOOBiSecNC.secOOBi_secNC_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBiSecNC.secOOBi_secNC_functional.fails via BluetoothClassicPairing_SecOOBiSecNC.secOOBi_secNC_functional_refutation

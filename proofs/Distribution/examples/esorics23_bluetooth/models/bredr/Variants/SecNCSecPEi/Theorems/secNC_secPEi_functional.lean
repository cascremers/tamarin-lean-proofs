import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecPEi.BluetoothBredrSecNCSecPEiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecPEi.secNC_secPEi_functional` of `examples/esorics23-bluetooth/models/bredr+SecNCSecPEi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecPEi.secNC_secPEi_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecPEi.deep _root_.BluetoothClassicPairing_SecNCSecPEi.secNC_secPEi_functional.deep :=
  BluetoothClassicPairing_SecNCSecPEi.secNC_secPEi_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecPEi.secNC_secPEi_functional.holds via BluetoothClassicPairing_SecNCSecPEi.secNC_secPEi_functional_proof

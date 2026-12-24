import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecOOBo.BluetoothBredrSecNCSecOOBoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCSecOOBo.secNC_secOOBo_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecNCSecOOBo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecOOBo.secNC_secOOBo_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecOOBo.deep _root_.BluetoothClassicPairing_SecNCSecOOBo.secNC_secOOBo_auth_init.deep :=
  BluetoothClassicPairing_SecNCSecOOBo.secNC_secOOBo_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecOOBo.secNC_secOOBo_auth_init.holds via BluetoothClassicPairing_SecNCSecOOBo.secNC_secOOBo_auth_init_proof

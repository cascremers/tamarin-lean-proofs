import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCLegPINo.BluetoothBredrSecNCLegPINoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecNCLegPINo.secNC_legPINo_auth_init` of `examples/esorics23-bluetooth/models/bredr+SecNCLegPINo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCLegPINo.secNC_legPINo_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCLegPINo.deep _root_.BluetoothClassicPairing_SecNCLegPINo.secNC_legPINo_auth_init.deep :=
  BluetoothClassicPairing_SecNCLegPINo.secNC_legPINo_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCLegPINo.secNC_legPINo_auth_init.holds via BluetoothClassicPairing_SecNCLegPINo.secNC_legPINo_auth_init_proof

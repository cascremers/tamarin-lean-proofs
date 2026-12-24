import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiSecJW.BluetoothBredrLegPINiSecJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINiSecJW.legPINi_secJW_auth_init` of `examples/esorics23-bluetooth/models/bredr+LegPINiSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiSecJW.legPINi_secJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINiSecJW.deep _root_.BluetoothClassicPairing_LegPINiSecJW.legPINi_secJW_auth_init.deep :=
  BluetoothClassicPairing_LegPINiSecJW.legPINi_secJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiSecJW.legPINi_secJW_auth_init.holds via BluetoothClassicPairing_LegPINiSecJW.legPINi_secJW_auth_init_proof

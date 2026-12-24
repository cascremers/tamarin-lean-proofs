import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecJW.BluetoothBredrLegPINoSecJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINoSecJW.legPINo_secJW_auth_init` of `examples/esorics23-bluetooth/models/bredr+LegPINoSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoSecJW.legPINo_secJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINoSecJW.deep _root_.BluetoothClassicPairing_LegPINoSecJW.legPINo_secJW_auth_init.deep :=
  BluetoothClassicPairing_LegPINoSecJW.legPINo_secJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoSecJW.legPINo_secJW_auth_init.holds via BluetoothClassicPairing_LegPINoSecJW.legPINo_secJW_auth_init_proof

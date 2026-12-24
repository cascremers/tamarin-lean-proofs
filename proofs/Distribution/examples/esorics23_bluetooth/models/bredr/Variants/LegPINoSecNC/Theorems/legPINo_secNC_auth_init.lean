import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecNC.BluetoothBredrLegPINoSecNCSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINoSecNC.legPINo_secNC_auth_init` of `examples/esorics23-bluetooth/models/bredr+LegPINoSecNC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoSecNC.legPINo_secNC_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINoSecNC.deep _root_.BluetoothClassicPairing_LegPINoSecNC.legPINo_secNC_auth_init.deep :=
  BluetoothClassicPairing_LegPINoSecNC.legPINo_secNC_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINoSecNC.legPINo_secNC_auth_init.holds via BluetoothClassicPairing_LegPINoSecNC.legPINo_secNC_auth_init_proof

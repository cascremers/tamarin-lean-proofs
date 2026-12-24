import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiSecJW.BluetoothBleLegPEiSecJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEiSecJW.legPEi_secJW_auth_init` of `examples/esorics23-bluetooth/models/ble+LegPEiSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiSecJW.legPEi_secJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEiSecJW.deep _root_.BluetoothLowEnergyPairing_LegPEiSecJW.legPEi_secJW_auth_init.deep :=
  BluetoothLowEnergyPairing_LegPEiSecJW.legPEi_secJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiSecJW.legPEi_secJW_auth_init.holds via BluetoothLowEnergyPairing_LegPEiSecJW.legPEi_secJW_auth_init_proof

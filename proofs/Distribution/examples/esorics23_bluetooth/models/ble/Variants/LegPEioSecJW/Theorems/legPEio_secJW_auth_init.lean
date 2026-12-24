import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioSecJW.BluetoothBleLegPEioSecJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEioSecJW.legPEio_secJW_auth_init` of `examples/esorics23-bluetooth/models/ble+LegPEioSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioSecJW.legPEio_secJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEioSecJW.deep _root_.BluetoothLowEnergyPairing_LegPEioSecJW.legPEio_secJW_auth_init.deep :=
  BluetoothLowEnergyPairing_LegPEioSecJW.legPEio_secJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioSecJW.legPEio_secJW_auth_init.holds via BluetoothLowEnergyPairing_LegPEioSecJW.legPEio_secJW_auth_init_proof

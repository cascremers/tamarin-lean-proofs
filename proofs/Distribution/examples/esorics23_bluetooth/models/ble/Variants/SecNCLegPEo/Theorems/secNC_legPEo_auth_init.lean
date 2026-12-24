import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegPEo.BluetoothBleSecNCLegPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCLegPEo.secNC_legPEo_auth_init` of `examples/esorics23-bluetooth/models/ble+SecNCLegPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegPEo.secNC_legPEo_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCLegPEo.deep _root_.BluetoothLowEnergyPairing_SecNCLegPEo.secNC_legPEo_auth_init.deep :=
  BluetoothLowEnergyPairing_SecNCLegPEo.secNC_legPEo_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegPEo.secNC_legPEo_auth_init.holds via BluetoothLowEnergyPairing_SecNCLegPEo.secNC_legPEo_auth_init_proof

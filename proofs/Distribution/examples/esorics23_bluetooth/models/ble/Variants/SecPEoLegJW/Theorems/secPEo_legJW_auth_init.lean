import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoLegJW.BluetoothBleSecPEoLegJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEoLegJW.secPEo_legJW_auth_init` of `examples/esorics23-bluetooth/models/ble+SecPEoLegJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoLegJW.secPEo_legJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEoLegJW.deep _root_.BluetoothLowEnergyPairing_SecPEoLegJW.secPEo_legJW_auth_init.deep :=
  BluetoothLowEnergyPairing_SecPEoLegJW.secPEo_legJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoLegJW.secPEo_legJW_auth_init.holds via BluetoothLowEnergyPairing_SecPEoLegJW.secPEo_legJW_auth_init_proof

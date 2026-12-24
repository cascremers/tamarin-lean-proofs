import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioSecJW.BluetoothBleSecPEioSecJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEioSecJW.secPEio_secJW_auth_init` of `examples/esorics23-bluetooth/models/ble+SecPEioSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioSecJW.secPEio_secJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEioSecJW.deep _root_.BluetoothLowEnergyPairing_SecPEioSecJW.secPEio_secJW_auth_init.deep :=
  BluetoothLowEnergyPairing_SecPEioSecJW.secPEio_secJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioSecJW.secPEio_secJW_auth_init.holds via BluetoothLowEnergyPairing_SecPEioSecJW.secPEio_secJW_auth_init_proof

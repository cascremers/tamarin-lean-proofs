import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoSecPEo.BluetoothBleSecPEoSecPEoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEoSecPEo.secPEo_secPEo_auth_init` of `examples/esorics23-bluetooth/models/ble+SecPEoSecPEo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoSecPEo.secPEo_secPEo_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEoSecPEo.deep _root_.BluetoothLowEnergyPairing_SecPEoSecPEo.secPEo_secPEo_auth_init.deep :=
  BluetoothLowEnergyPairing_SecPEoSecPEo.secPEo_secPEo_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoSecPEo.secPEo_secPEo_auth_init.holds via BluetoothLowEnergyPairing_SecPEoSecPEo.secPEo_secPEo_auth_init_proof

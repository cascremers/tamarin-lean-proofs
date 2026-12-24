import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoSecPEio.BluetoothBleSecPEoSecPEioAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEoSecPEio.secPEo_secPEio_auth_init` of `examples/esorics23-bluetooth/models/ble+SecPEoSecPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoSecPEio.secPEo_secPEio_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEoSecPEio.deep _root_.BluetoothLowEnergyPairing_SecPEoSecPEio.secPEo_secPEio_auth_init.deep :=
  BluetoothLowEnergyPairing_SecPEoSecPEio.secPEo_secPEio_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEoSecPEio.secPEo_secPEio_auth_init.fails via BluetoothLowEnergyPairing_SecPEoSecPEio.secPEo_secPEio_auth_init_refutation

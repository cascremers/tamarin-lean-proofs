import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioLegPEo.BluetoothBleSecPEioLegPEoAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEioLegPEo.secPEio_legPEo_auth_init` of `examples/esorics23-bluetooth/models/ble+SecPEioLegPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioLegPEo.secPEio_legPEo_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEioLegPEo.deep _root_.BluetoothLowEnergyPairing_SecPEioLegPEo.secPEio_legPEo_auth_init.deep :=
  BluetoothLowEnergyPairing_SecPEioLegPEo.secPEio_legPEo_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioLegPEo.secPEio_legPEo_auth_init.fails via BluetoothLowEnergyPairing_SecPEioLegPEo.secPEio_legPEo_auth_init_refutation

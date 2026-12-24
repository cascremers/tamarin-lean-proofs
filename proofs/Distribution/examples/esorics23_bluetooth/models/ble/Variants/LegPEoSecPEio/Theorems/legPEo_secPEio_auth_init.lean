import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecPEio.BluetoothBleLegPEoSecPEioAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEoSecPEio.legPEo_secPEio_auth_init` of `examples/esorics23-bluetooth/models/ble+LegPEoSecPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecPEio.legPEo_secPEio_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEoSecPEio.deep _root_.BluetoothLowEnergyPairing_LegPEoSecPEio.legPEo_secPEio_auth_init.deep :=
  BluetoothLowEnergyPairing_LegPEoSecPEio.legPEo_secPEio_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecPEio.legPEo_secPEio_auth_init.fails via BluetoothLowEnergyPairing_LegPEoSecPEio.legPEo_secPEio_auth_init_refutation

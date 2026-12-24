import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiSecPEo.BluetoothBleLegPEiSecPEoAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEiSecPEo.legPEi_secPEo_auth_init` of `examples/esorics23-bluetooth/models/ble+LegPEiSecPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiSecPEo.legPEi_secPEo_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEiSecPEo.deep _root_.BluetoothLowEnergyPairing_LegPEiSecPEo.legPEi_secPEo_auth_init.deep :=
  BluetoothLowEnergyPairing_LegPEiSecPEo.legPEi_secPEo_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiSecPEo.legPEi_secPEo_auth_init.fails via BluetoothLowEnergyPairing_LegPEiSecPEo.legPEi_secPEo_auth_init_refutation

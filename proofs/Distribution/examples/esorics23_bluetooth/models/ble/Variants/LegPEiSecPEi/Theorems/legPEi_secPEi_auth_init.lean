import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiSecPEi.BluetoothBleLegPEiSecPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEiSecPEi.legPEi_secPEi_auth_init` of `examples/esorics23-bluetooth/models/ble+LegPEiSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiSecPEi.legPEi_secPEi_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEiSecPEi.deep _root_.BluetoothLowEnergyPairing_LegPEiSecPEi.legPEi_secPEi_auth_init.deep :=
  BluetoothLowEnergyPairing_LegPEiSecPEi.legPEi_secPEi_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiSecPEi.legPEi_secPEi_auth_init.fails via BluetoothLowEnergyPairing_LegPEiSecPEi.legPEi_secPEi_auth_init_refutation

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecPEi.BluetoothBleLegPEoSecPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEoSecPEi.legPEo_secPEi_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegPEoSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecPEi.legPEo_secPEi_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEoSecPEi.deep _root_.BluetoothLowEnergyPairing_LegPEoSecPEi.legPEo_secPEi_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegPEoSecPEi.legPEo_secPEi_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoSecPEi.legPEo_secPEi_auth_resp.fails via BluetoothLowEnergyPairing_LegPEoSecPEi.legPEo_secPEi_auth_resp_refutation

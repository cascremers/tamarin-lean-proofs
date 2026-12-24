import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiLegPEo.BluetoothBleLegPEiLegPEoAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEiLegPEo.legPEi_legPEo_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegPEiLegPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiLegPEo.legPEi_legPEo_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEiLegPEo.deep _root_.BluetoothLowEnergyPairing_LegPEiLegPEo.legPEi_legPEo_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegPEiLegPEo.legPEi_legPEo_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiLegPEo.legPEi_legPEo_auth_resp.fails via BluetoothLowEnergyPairing_LegPEiLegPEo.legPEi_legPEo_auth_resp_refutation

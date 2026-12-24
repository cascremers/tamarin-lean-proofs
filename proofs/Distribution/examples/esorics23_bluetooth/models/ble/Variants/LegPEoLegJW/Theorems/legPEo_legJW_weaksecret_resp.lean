import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegJW.BluetoothBleLegPEoLegJWAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEoLegJW.legPEo_legJW_weaksecret_resp` of `examples/esorics23-bluetooth/models/ble+LegPEoLegJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoLegJW.legPEo_legJW_weaksecret_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEoLegJW.deep _root_.BluetoothLowEnergyPairing_LegPEoLegJW.legPEo_legJW_weaksecret_resp.deep :=
  BluetoothLowEnergyPairing_LegPEoLegJW.legPEo_legJW_weaksecret_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEoLegJW.legPEo_legJW_weaksecret_resp.fails via BluetoothLowEnergyPairing_LegPEoLegJW.legPEo_legJW_weaksecret_resp_refutation

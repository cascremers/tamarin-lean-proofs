import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegJW.BluetoothBleLegJWLegJWAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWLegJW.legJW_legJW_weaksecret_resp` of `examples/esorics23-bluetooth/models/ble+LegJWLegJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegJW.legJW_legJW_weaksecret_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWLegJW.deep _root_.BluetoothLowEnergyPairing_LegJWLegJW.legJW_legJW_weaksecret_resp.deep :=
  BluetoothLowEnergyPairing_LegJWLegJW.legJW_legJW_weaksecret_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWLegJW.legJW_legJW_weaksecret_resp.fails via BluetoothLowEnergyPairing_LegJWLegJW.legJW_legJW_weaksecret_resp_refutation

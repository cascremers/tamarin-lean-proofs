import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiLegPEi.BluetoothBleSecPEiLegPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEiLegPEi.secPEi_legPEi_auth_resp` of `examples/esorics23-bluetooth/models/ble+SecPEiLegPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiLegPEi.secPEi_legPEi_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEiLegPEi.deep _root_.BluetoothLowEnergyPairing_SecPEiLegPEi.secPEi_legPEi_auth_resp.deep :=
  BluetoothLowEnergyPairing_SecPEiLegPEi.secPEi_legPEi_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiLegPEi.secPEi_legPEi_auth_resp.fails via BluetoothLowEnergyPairing_SecPEiLegPEi.secPEi_legPEi_auth_resp_refutation

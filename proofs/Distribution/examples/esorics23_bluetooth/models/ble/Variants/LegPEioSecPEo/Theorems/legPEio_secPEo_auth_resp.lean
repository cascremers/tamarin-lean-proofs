import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioSecPEo.BluetoothBleLegPEioSecPEoAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEioSecPEo.legPEio_secPEo_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegPEioSecPEo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioSecPEo.legPEio_secPEo_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEioSecPEo.deep _root_.BluetoothLowEnergyPairing_LegPEioSecPEo.legPEio_secPEo_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegPEioSecPEo.legPEio_secPEo_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEioSecPEo.legPEio_secPEo_auth_resp.fails via BluetoothLowEnergyPairing_LegPEioSecPEo.legPEio_secPEo_auth_resp_refutation

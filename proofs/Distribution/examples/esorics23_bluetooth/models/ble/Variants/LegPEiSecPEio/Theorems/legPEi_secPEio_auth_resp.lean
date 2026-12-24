import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiSecPEio.BluetoothBleLegPEiSecPEioAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEiSecPEio.legPEi_secPEio_auth_resp` of `examples/esorics23-bluetooth/models/ble+LegPEiSecPEio.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiSecPEio.legPEi_secPEio_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEiSecPEio.deep _root_.BluetoothLowEnergyPairing_LegPEiSecPEio.legPEi_secPEio_auth_resp.deep :=
  BluetoothLowEnergyPairing_LegPEiSecPEio.legPEi_secPEio_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiSecPEio.legPEi_secPEio_auth_resp.fails via BluetoothLowEnergyPairing_LegPEiSecPEio.legPEi_secPEio_auth_resp_refutation

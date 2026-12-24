import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiSecOOBo.Replay.secOOBi_secOOBo_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBiSecOOBo.secOOBi_secOOBo_functional` of `examples/esorics23-bluetooth/models/ble+SecOOBiSecOOBo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiSecOOBo.secOOBi_secOOBo_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBiSecOOBo.deep _root_.BluetoothLowEnergyPairing_SecOOBiSecOOBo.secOOBi_secOOBo_functional.deep :=
  BluetoothLowEnergyPairing_SecOOBiSecOOBo.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiSecOOBo.secOOBi_secOOBo_functional.holds via BluetoothLowEnergyPairing_SecOOBiSecOOBo.Replay.proof

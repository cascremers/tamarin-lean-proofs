import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecOOBi.Replay.secOOBo_secOOBi_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBoSecOOBi.secOOBo_secOOBi_functional` of `examples/esorics23-bluetooth/models/ble+SecOOBoSecOOBi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBoSecOOBi.secOOBo_secOOBi_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBoSecOOBi.deep _root_.BluetoothLowEnergyPairing_SecOOBoSecOOBi.secOOBo_secOOBi_functional.deep :=
  BluetoothLowEnergyPairing_SecOOBoSecOOBi.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBoSecOOBi.secOOBo_secOOBi_functional.holds via BluetoothLowEnergyPairing_SecOOBoSecOOBi.Replay.proof

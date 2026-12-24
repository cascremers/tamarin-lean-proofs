import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioSecOOBio.Replay.secOOBio_secOOBio_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBioSecOOBio.secOOBio_secOOBio_functional` of `examples/esorics23-bluetooth/models/ble+SecOOBioSecOOBio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBioSecOOBio.secOOBio_secOOBio_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBioSecOOBio.deep _root_.BluetoothLowEnergyPairing_SecOOBioSecOOBio.secOOBio_secOOBio_functional.deep :=
  BluetoothLowEnergyPairing_SecOOBioSecOOBio.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBioSecOOBio.secOOBio_secOOBio_functional.holds via BluetoothLowEnergyPairing_SecOOBioSecOOBio.Replay.proof

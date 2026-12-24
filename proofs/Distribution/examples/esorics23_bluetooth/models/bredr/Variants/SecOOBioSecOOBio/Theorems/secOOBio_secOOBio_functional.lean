import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioSecOOBio.Replay.secOOBio_secOOBio_functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecOOBioSecOOBio.secOOBio_secOOBio_functional` of `examples/esorics23-bluetooth/models/bredr+SecOOBioSecOOBio.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBioSecOOBio.secOOBio_secOOBio_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecOOBioSecOOBio.deep _root_.BluetoothClassicPairing_SecOOBioSecOOBio.secOOBio_secOOBio_functional.deep :=
  BluetoothClassicPairing_SecOOBioSecOOBio.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecOOBioSecOOBio.secOOBio_secOOBio_functional.holds via BluetoothClassicPairing_SecOOBioSecOOBio.Replay.proof

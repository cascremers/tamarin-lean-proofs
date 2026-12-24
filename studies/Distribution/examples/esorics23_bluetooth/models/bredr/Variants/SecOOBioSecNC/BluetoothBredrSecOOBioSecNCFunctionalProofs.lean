import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBioSecNC

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBio_secNC_functional_refutation : ¬ secOOBio_secNC_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_secNC_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBioSecNC

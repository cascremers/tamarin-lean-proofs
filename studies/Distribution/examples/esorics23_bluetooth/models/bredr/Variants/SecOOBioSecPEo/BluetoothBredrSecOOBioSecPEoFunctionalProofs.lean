import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBioSecPEo

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBio_secPEo_functional_refutation : ¬ secOOBio_secPEo_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_secPEo_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBioSecPEo

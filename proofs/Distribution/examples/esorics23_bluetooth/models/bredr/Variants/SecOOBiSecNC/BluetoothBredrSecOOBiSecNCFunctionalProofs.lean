import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBiSecNC

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBi_secNC_functional_refutation : ¬ secOOBi_secNC_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_secNC_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBiSecNC

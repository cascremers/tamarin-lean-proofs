import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBoSecNC

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBo_secNC_functional_refutation : ¬ secOOBo_secNC_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_secNC_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBoSecNC

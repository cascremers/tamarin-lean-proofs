import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecJWSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secJW_secOOBi_functional_refutation : ¬ secJW_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep secJW_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecJWSecOOBi

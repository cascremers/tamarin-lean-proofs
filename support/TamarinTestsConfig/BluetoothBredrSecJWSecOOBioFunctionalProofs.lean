import TamarinTestsConfig.BluetoothBredrSecJWSecOOBio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecJWSecOOBio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secJW_secOOBio_functional_refutation : ¬ secJW_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep secJW_secOOBio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "RespWaitOOBInput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecJWSecOOBio

import TamarinTestsConfig.BluetoothBredrSecPEoSecOOBio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecPEoSecOOBio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secPEo_secOOBio_functional_refutation : ¬ secPEo_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep secPEo_secOOBio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "RespWaitOOBInput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecPEoSecOOBio

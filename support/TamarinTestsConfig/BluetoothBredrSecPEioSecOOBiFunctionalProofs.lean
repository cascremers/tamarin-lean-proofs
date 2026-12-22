import TamarinTestsConfig.BluetoothBredrSecPEioSecOOBi
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecPEioSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secPEio_secOOBi_functional_refutation : ¬ secPEio_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep secPEio_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecPEioSecOOBi

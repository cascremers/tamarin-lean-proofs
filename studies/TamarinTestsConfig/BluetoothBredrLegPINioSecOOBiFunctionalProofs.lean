import TamarinTestsConfig.BluetoothBredrLegPINioSecOOBi
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINioSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legPINio_secOOBi_functional_refutation : ¬ legPINio_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep legPINio_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINioSecOOBi

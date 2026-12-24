import TamarinTestsConfig.BluetoothBredrLegPINiSecOOBi
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINiSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legPINi_secOOBi_functional_refutation : ¬ legPINi_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep legPINi_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINiSecOOBi

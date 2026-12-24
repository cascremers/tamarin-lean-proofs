import TamarinTestsConfig.BluetoothBredrLegPINiSecOOBio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINiSecOOBio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legPINi_secOOBio_functional_refutation : ¬ legPINi_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep legPINi_secOOBio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "RespWaitOOBInput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINiSecOOBio

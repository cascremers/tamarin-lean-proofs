import TamarinTestsConfig.BluetoothBredrLegPINoSecOOBio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINoSecOOBio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legPINo_secOOBio_functional_refutation : ¬ legPINo_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep legPINo_secOOBio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "RespWaitOOBInput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINoSecOOBio

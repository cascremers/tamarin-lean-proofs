import TamarinTestsConfig.BluetoothBleSecOOBiSecJW
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBiSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBi_secJW_functional_refutation : ¬ secOOBi_secJW_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_secJW_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecOOBSendRandom",
      "InitDoneSecOOBexchange",
      "InitWaitOOBOutput",
      "RespOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBiSecJW

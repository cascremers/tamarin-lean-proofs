import TamarinTestsConfig.BluetoothBleSecNCSecJW
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecNCSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secNC_secJW_functional_refutation : ¬ secNC_secJW_functional :=
  Bluetooth.Functionality.incompatible deep secNC_secJW_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCSecJW

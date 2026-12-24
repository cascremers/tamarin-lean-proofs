import TamarinTestsConfig.BluetoothBleSecNCSecOOBi
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecNCSecOOBi

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secNC_secOOBi_functional_refutation : ¬ secNC_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep secNC_secOOBi_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCSecOOBi

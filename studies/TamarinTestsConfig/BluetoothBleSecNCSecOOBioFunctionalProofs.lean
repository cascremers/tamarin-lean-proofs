import TamarinTestsConfig.BluetoothBleSecNCSecOOBio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecNCSecOOBio

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secNC_secOOBio_functional_refutation : ¬ secNC_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep secNC_secOOBio_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCSecOOBio

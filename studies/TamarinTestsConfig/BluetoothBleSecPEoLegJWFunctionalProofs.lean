import TamarinTestsConfig.BluetoothBleSecPEoLegJW
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecPEoLegJW

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secPEo_legJW_functional_refutation : ¬ secPEo_legJW_functional :=
  Bluetooth.Functionality.incompatible deep secPEo_legJW_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecPESendRandom2",
      "InitSecPESendConfirm2",
      "InitSecPEEndPart1",
      "InitSecPESendRandom1",
      "InitSecPESendConfirm1",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEoLegJW

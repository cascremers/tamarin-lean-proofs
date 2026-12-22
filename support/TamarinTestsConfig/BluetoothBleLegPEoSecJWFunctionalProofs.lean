import TamarinTestsConfig.BluetoothBleLegPEoSecJW
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEoSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEo_secJW_functional_refutation : ¬ legPEo_secJW_functional :=
  Bluetooth.Functionality.incompatible deep legPEo_secJW_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoSecJW

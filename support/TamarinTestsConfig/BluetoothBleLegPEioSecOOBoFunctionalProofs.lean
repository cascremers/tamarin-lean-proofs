import TamarinTestsConfig.BluetoothBleLegPEioSecOOBo
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEioSecOOBo

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEio_secOOBo_functional_refutation : ¬ legPEio_secOOBo_functional :=
  Bluetooth.Functionality.incompatible deep legPEio_secOOBo_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEioSecOOBo

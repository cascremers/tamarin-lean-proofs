import TamarinTestsConfig.BluetoothBleLegPEioSecOOBio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEioSecOOBio

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEio_secOOBio_functional_refutation : ¬ legPEio_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep legPEio_secOOBio_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEioSecOOBio

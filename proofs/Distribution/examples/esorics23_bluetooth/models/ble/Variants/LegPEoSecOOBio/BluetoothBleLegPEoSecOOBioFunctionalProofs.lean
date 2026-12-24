import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEoSecOOBio

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEo_secOOBio_functional_refutation : ¬ legPEo_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep legPEo_secOOBio_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoSecOOBio

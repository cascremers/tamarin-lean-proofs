import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEiSecOOBio

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEi_secOOBio_functional_refutation : ¬ legPEi_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep legPEi_secOOBio_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEiSecOOBio

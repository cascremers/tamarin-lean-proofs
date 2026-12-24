import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEiSecOOBo

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEi_secOOBo_functional_refutation : ¬ legPEi_secOOBo_functional :=
  Bluetooth.Functionality.incompatible deep legPEi_secOOBo_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEiSecOOBo

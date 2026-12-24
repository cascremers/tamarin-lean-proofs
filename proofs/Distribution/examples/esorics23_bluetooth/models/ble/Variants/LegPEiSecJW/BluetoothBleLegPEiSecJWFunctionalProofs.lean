import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEiSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEi_secJW_functional_refutation : ¬ legPEi_secJW_functional :=
  Bluetooth.Functionality.incompatible deep legPEi_secJW_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEiSecJW

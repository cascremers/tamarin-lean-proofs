import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEioSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEio_secJW_functional_refutation : ¬ legPEio_secJW_functional :=
  Bluetooth.Functionality.incompatible deep legPEio_secJW_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEioSecJW

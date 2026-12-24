import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioLegJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEioLegJW

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEio_legJW_functional_refutation : ¬ legPEio_legJW_functional :=
  Bluetooth.Functionality.incompatible deep legPEio_legJW_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEioLegJW

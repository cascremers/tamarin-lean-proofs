import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEoLegJW

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEo_legJW_functional_refutation : ¬ legPEo_legJW_functional :=
  Bluetooth.Functionality.incompatible deep legPEo_legJW_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoLegJW

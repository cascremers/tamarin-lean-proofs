import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiLegJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEiLegJW

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPEi_legJW_functional_refutation : ¬ legPEi_legJW_functional :=
  Bluetooth.Functionality.incompatible deep legPEi_legJW_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEiLegJW

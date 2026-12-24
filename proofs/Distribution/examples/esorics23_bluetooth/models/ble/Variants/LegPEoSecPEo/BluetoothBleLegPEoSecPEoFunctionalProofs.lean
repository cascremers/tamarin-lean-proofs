import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothConfirmProofs

namespace BluetoothLowEnergyPairing_LegPEoSecPEo
open Bluetooth.Functionality

set_option maxHeartbeats 1500000 in
/-- The displays cannot agree in this configuration. -/
theorem displaysDiffer : NoConfirmation deep :=
  noConfirmation deep InitDoLegPEo.deep RespChooseSecPEo.deep
    (.var ⟨"passkey", .fresh⟩)
    (.var ⟨"passkey", .fresh⟩)
    (by decide +kernel) rfl rfl
    (freshApart (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Pairing requires the unavailable common confirmation. -/
theorem legPEo_secPEo_functional_refutation : ¬ legPEo_secPEo_functional :=
  incompatibleDisplays deep legPEo_secPEo_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitExpectKeysize",
      "InitDonePairing",
      "InitSentRandom",
      "InitSentConfirm",
      "InitDoLegPairing",
      "InitUserProceed" ]
    displaysDiffer rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoSecPEo

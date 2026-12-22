import TamarinTestsConfig.BluetoothBleLegPEoLegPEo
import TamarinTestsConfig.BluetoothConfirmProofs

namespace BluetoothLowEnergyPairing_LegPEoLegPEo
open Bluetooth.Functionality

set_option maxHeartbeats 1500000 in
/-- The displays cannot agree in this configuration. -/
theorem displaysDiffer : NoConfirmation deep :=
  noConfirmation deep InitDoLegPEo.deep RespDoLegPEo.deep
    (.var ⟨"passkey", .fresh⟩)
    (.var ⟨"passkey", .fresh⟩)
    (by decide +kernel) rfl rfl
    (freshApart (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Pairing requires the unavailable common confirmation. -/
theorem legPEo_legPEo_functional_refutation : ¬ legPEo_legPEo_functional :=
  incompatibleDisplays deep legPEo_legPEo_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    displaysDiffer rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoLegPEo

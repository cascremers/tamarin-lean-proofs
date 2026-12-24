import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothConfirmProofs

namespace BluetoothClassicPairing_LegPINoSecPEo
open Bluetooth.Functionality

set_option maxHeartbeats 1500000 in
/-- The displays cannot agree in this configuration. -/
theorem displaysDiffer : NoConfirmation deep :=
  noConfirmation deep InitDoLegPINo.deep RespChooseSecPEo.deep
    (.var ⟨"pin", .fresh⟩)
    (.var ⟨"passkey", .fresh⟩)
    (by decide +kernel) rfl rfl
    (freshApart (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Pairing requires the unavailable common confirmation. -/
theorem legPINo_secPEo_functional_refutation : ¬ legPINo_secPEo_functional :=
  incompatibleDisplays deep legPINo_secPEo_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    displaysDiffer rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINoSecPEo

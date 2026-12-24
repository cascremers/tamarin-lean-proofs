import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothConfirmProofs

namespace BluetoothLowEnergyPairing_SecPEoSecPEo
open Bluetooth.Functionality

set_option maxHeartbeats 1500000 in
/-- The displays cannot agree in this configuration. -/
theorem displaysDiffer : NoConfirmation deep :=
  noConfirmation deep InitChooseSecPEo.deep RespChooseSecPEo.deep
    (.var ⟨"passkey", .fresh⟩)
    (.var ⟨"passkey", .fresh⟩)
    (by decide +kernel) rfl rfl
    (freshApart (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Pairing requires the unavailable common confirmation. -/
theorem secPEo_secPEo_functional_refutation : ¬ secPEo_secPEo_functional :=
  incompatibleDisplays deep secPEo_secPEo_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    displaysDiffer rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEoSecPEo

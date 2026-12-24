import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoLegPINo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothConfirmProofs

namespace BluetoothClassicPairing_SecPEoLegPINo
open Bluetooth.Functionality

set_option maxHeartbeats 1500000 in
/-- The displays cannot agree in this configuration. -/
theorem displaysDiffer : NoConfirmation deep :=
  noConfirmation deep InitChooseSecPEo.deep RespDoLegPINo.deep
    (.var ⟨"passkey", .fresh⟩)
    (.var ⟨"pin", .fresh⟩)
    (by decide +kernel) rfl rfl
    (freshApart (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Pairing requires the unavailable common confirmation. -/
theorem secPEo_legPINo_functional_refutation : ¬ secPEo_legPINo_functional :=
  incompatibleDisplays deep secPEo_legPINo_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecPESendRandom2",
      "InitSecPESendConfirm2",
      "InitSecPEEndPart1",
      "InitSecPESendRandom1",
      "InitSecPESendConfirm1",
      "InitUserProceed" ]
    displaysDiffer rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecPEoLegPINo

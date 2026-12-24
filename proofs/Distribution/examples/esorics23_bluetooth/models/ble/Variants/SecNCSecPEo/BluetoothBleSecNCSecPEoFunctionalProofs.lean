import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothNumberProofs

namespace BluetoothLowEnergyPairing_SecNCSecPEo
open Bluetooth.Functionality

set_option maxHeartbeats 1500000 in
/-- The displays cannot agree in this configuration. -/
theorem displaysDiffer : NoConfirmation deep :=
  noConfirmation deep InitSecNCRecvRandom.deep RespChooseSecPEo.deep
    (.app "g2" [.var ⟨"pkI", .msg⟩, .var ⟨"pkR", .msg⟩, .var ⟨"ni", .fresh⟩, .var ⟨"nr", .msg⟩])
    (.var ⟨"passkey", .fresh⟩)
    (by decide +kernel) rfl rfl
    (numberFreshApart (by bluetooth_number_equations) rfl rfl)

/-- Pairing requires the unavailable common confirmation. -/
theorem secNC_secPEo_functional_refutation : ¬ secNC_secPEo_functional :=
  incompatibleDisplays deep secNC_secPEo_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitUserProceed" ]
    displaysDiffer rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCSecPEo

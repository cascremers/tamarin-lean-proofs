import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothNumberProofs

namespace BluetoothLowEnergyPairing_SecPEoSecNC
open Bluetooth.Functionality

set_option maxHeartbeats 1500000 in
/-- The displays cannot agree in this configuration. -/
theorem displaysDiffer : NoConfirmation deep :=
  noConfirmation deep InitChooseSecPEo.deep RespSecNCSendRandom.deep
    (.var ⟨"passkey", .fresh⟩)
    (.app "g2" [.var ⟨"pkI", .msg⟩, .var ⟨"pkR", .msg⟩, .var ⟨"ni", .msg⟩, .var ⟨"nr", .fresh⟩])
    (by decide +kernel) rfl rfl
    (freshNumberApart (by bluetooth_number_equations) rfl rfl)

/-- Pairing requires the unavailable common confirmation. -/
theorem secPEo_secNC_functional_refutation : ¬ secPEo_secNC_functional :=
  incompatibleDisplays deep secPEo_secNC_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespUserProceed" ]
    displaysDiffer rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEoSecNC

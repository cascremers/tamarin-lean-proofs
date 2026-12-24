import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothNumberProofs

namespace BluetoothClassicPairing_LegPINoSecNC
open Bluetooth.Functionality

set_option maxHeartbeats 1500000 in
/-- The displays cannot agree in this configuration. -/
theorem displaysDiffer : NoConfirmation deep :=
  noConfirmation deep InitDoLegPINo.deep RespSecNCSendRandom.deep
    (.var ⟨"pin", .fresh⟩)
    (.app "g" [.var ⟨"pkI", .msg⟩, .var ⟨"pkR", .msg⟩, .var ⟨"ni", .msg⟩, .var ⟨"nr", .fresh⟩])
    (by decide +kernel) rfl rfl
    (freshNumberApart (by bluetooth_number_equations) rfl rfl)

/-- Pairing requires the unavailable common confirmation. -/
theorem legPINo_secNC_functional_refutation : ¬ legPINo_secNC_functional :=
  incompatibleDisplays deep legPINo_secNC_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespUserProceed" ]
    displaysDiffer rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINoSecNC

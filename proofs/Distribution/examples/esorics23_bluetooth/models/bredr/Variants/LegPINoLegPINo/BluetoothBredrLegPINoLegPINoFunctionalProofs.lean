import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoLegPINo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothConfirmProofs

namespace BluetoothClassicPairing_LegPINoLegPINo
open Bluetooth.Functionality

set_option maxHeartbeats 1500000 in
/-- The displays cannot agree in this configuration. -/
theorem displaysDiffer : NoConfirmation deep :=
  noConfirmation deep InitDoLegPINo.deep RespDoLegPINo.deep
    (.var ⟨"pin", .fresh⟩)
    (.var ⟨"pin", .fresh⟩)
    (by decide +kernel) rfl rfl
    (freshApart (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Pairing requires the unavailable common confirmation. -/
theorem legPINo_legPINo_functional_refutation : ¬ legPINo_legPINo_functional :=
  incompatibleDisplays deep legPINo_legPINo_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitClaimantAuth2",
      "InitVerifierSendAuth2",
      "InitVerifierAuth1",
      "InitClaimantAuth1",
      "InitBeginAuth",
      "InitFinishedKeyDerivation",
      "InitSendCompRand",
      "InitDoLegPairing",
      "InitUserProceed" ]
    displaysDiffer rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINoLegPINo

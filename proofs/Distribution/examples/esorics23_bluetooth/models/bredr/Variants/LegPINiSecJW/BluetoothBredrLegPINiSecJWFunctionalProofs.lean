import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINiSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPINi_secJW_functional_refutation : ¬ legPINi_secJW_functional :=
  Bluetooth.Functionality.incompatible deep legPINi_secJW_functional.deep
    [ "InitiatorFinishedLegPairing",
      "InitClaimantAuth2",
      "InitVerifierSendAuth2",
      "InitVerifierAuth1",
      "InitClaimantAuth1",
      "InitBeginAuth",
      "InitFinishedKeyDerivation",
      "InitSendCompRand",
      "InitDoLegPairing",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINiSecJW

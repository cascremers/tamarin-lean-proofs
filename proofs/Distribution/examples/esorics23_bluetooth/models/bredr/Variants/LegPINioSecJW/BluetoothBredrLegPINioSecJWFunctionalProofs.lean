import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINioSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPINio_secJW_functional_refutation : ¬ legPINio_secJW_functional :=
  Bluetooth.Functionality.incompatible deep legPINio_secJW_functional.deep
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

end BluetoothClassicPairing_LegPINioSecJW

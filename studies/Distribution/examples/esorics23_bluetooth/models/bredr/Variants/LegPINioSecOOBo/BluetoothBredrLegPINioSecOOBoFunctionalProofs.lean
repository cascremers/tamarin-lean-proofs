import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINioSecOOBo

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPINio_secOOBo_functional_refutation : ¬ legPINio_secOOBo_functional :=
  Bluetooth.Functionality.incompatible deep legPINio_secOOBo_functional.deep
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

end BluetoothClassicPairing_LegPINioSecOOBo

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINoSecOOBo

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPINo_secOOBo_functional_refutation : ¬ legPINo_secOOBo_functional :=
  Bluetooth.Functionality.incompatible deep legPINo_secOOBo_functional.deep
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

end BluetoothClassicPairing_LegPINoSecOOBo

import TamarinTestsConfig.BluetoothBredrLegPINiSecOOBo
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINiSecOOBo

/-- The chosen modes cannot produce the required InitiatorFinishedLegPairing event. -/
theorem legPINi_secOOBo_functional_refutation : ¬ legPINi_secOOBo_functional :=
  Bluetooth.Functionality.incompatible deep legPINi_secOOBo_functional.deep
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

end BluetoothClassicPairing_LegPINiSecOOBo

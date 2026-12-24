import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoLegPINi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBoLegPINi

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBo_legPINi_functional_refutation : ¬ secOOBo_legPINi_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_legPINi_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespVerifierSendAuth2",
      "RespClaimantAuth2",
      "RespClaimantAuth1",
      "RespVerifierRecvAuth1",
      "RespFinishedKeyDerivation",
      "RespBeginAuth",
      "RespSendCompRand",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBoLegPINi

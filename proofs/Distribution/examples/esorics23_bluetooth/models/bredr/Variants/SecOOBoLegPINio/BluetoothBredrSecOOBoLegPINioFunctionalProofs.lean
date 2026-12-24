import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoLegPINio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBoLegPINio

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBo_legPINio_functional_refutation : ¬ secOOBo_legPINio_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_legPINio_functional.deep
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

end BluetoothClassicPairing_SecOOBoLegPINio

import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWLegPINo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecJWLegPINo

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secJW_legPINo_functional_refutation : ¬ secJW_legPINo_functional :=
  Bluetooth.Functionality.incompatible deep secJW_legPINo_functional.deep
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

end BluetoothClassicPairing_SecJWLegPINo

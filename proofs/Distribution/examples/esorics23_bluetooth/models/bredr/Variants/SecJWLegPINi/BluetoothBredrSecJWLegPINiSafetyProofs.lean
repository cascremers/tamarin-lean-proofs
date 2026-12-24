import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWLegPINi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_SecJWLegPINi

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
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

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secJW_legPINi_auth_resp_proof : secJW_legPINi_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secJW_legPINi_auth_resp.deep rfl (by decide +kernel)

theorem secJW_legPINi_weaksecret_resp_proof : secJW_legPINi_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secJW_legPINi_weaksecret_resp.deep rfl (by decide +kernel)

theorem secJW_legPINi_double_impersonation_proof : secJW_legPINi_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secJW_legPINi_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecJWLegPINi

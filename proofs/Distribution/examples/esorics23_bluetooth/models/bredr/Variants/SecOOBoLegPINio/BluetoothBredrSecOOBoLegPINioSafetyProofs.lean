import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoLegPINio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_SecOOBoLegPINio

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

theorem secOOBo_legPINio_auth_resp_proof : secOOBo_legPINio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_legPINio_auth_resp.deep rfl (by decide +kernel)

theorem secOOBo_legPINio_weaksecret_resp_proof : secOOBo_legPINio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_legPINio_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBo_legPINio_double_impersonation_proof : secOOBo_legPINio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_legPINio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecOOBoLegPINio

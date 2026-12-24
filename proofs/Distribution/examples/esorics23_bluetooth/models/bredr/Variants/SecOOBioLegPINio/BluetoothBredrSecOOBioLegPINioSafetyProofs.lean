import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioLegPINio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_SecOOBioLegPINio

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "ResponderFinishedLegPairing",
    "InitEndedDHKeyCheck",
    "RespVerifierSendAuth2",
    "RespClaimantAuth2",
    "InitSendDHKeyCheck",
    "RespClaimantAuth1",
    "RespVerifierRecvAuth1",
    "InitEndedStep2",
    "RespFinishedKeyDerivation",
    "RespBeginAuth",
    "InitSecOOBSendRandom",
    "RespSendCompRand",
    "InitDoneSecOOBexchange",
    "RespDoLegPairing",
    "InitWaitOOBOutput",
    "InitWaitOOBInput",
    "RespOOBchannel",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBio_legPINio_auth_init_proof : secOOBio_legPINio_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINio_auth_init.deep rfl (by decide +kernel)

theorem secOOBio_legPINio_auth_resp_proof : secOOBio_legPINio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINio_auth_resp.deep rfl (by decide +kernel)

theorem secOOBio_legPINio_weaksecret_init_proof : secOOBio_legPINio_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINio_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBio_legPINio_weaksecret_resp_proof : secOOBio_legPINio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINio_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBio_legPINio_double_impersonation_proof : secOOBio_legPINio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecOOBioLegPINio

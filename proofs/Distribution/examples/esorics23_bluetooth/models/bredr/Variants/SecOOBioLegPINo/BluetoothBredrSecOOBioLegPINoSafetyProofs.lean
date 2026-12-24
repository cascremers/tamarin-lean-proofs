import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioLegPINo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_SecOOBioLegPINo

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

theorem secOOBio_legPINo_auth_init_proof : secOOBio_legPINo_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINo_auth_init.deep rfl (by decide +kernel)

theorem secOOBio_legPINo_auth_resp_proof : secOOBio_legPINo_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINo_auth_resp.deep rfl (by decide +kernel)

theorem secOOBio_legPINo_weaksecret_init_proof : secOOBio_legPINo_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINo_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBio_legPINo_weaksecret_resp_proof : secOOBio_legPINo_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINo_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBio_legPINo_double_impersonation_proof : secOOBio_legPINo_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPINo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecOOBioLegPINo

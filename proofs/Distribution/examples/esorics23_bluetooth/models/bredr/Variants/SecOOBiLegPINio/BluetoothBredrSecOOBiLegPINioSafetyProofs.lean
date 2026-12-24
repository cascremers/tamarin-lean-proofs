import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiLegPINio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_SecOOBiLegPINio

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
    "RespOOBchannel",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBi_legPINio_auth_init_proof : secOOBi_legPINio_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPINio_auth_init.deep rfl (by decide +kernel)

theorem secOOBi_legPINio_auth_resp_proof : secOOBi_legPINio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPINio_auth_resp.deep rfl (by decide +kernel)

theorem secOOBi_legPINio_weaksecret_init_proof : secOOBi_legPINio_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPINio_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBi_legPINio_weaksecret_resp_proof : secOOBi_legPINio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPINio_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBi_legPINio_double_impersonation_proof : secOOBi_legPINio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPINio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecOOBiLegPINio

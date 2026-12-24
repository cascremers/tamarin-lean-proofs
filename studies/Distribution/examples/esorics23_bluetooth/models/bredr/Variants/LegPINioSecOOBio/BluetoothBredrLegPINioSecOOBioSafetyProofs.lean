import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_LegPINioSecOOBio

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedLegPairing",
    "ResponderFinishedSecPairing",
    "InitClaimantAuth2",
    "InitVerifierSendAuth2",
    "RespEndedDHKeyCheck",
    "InitVerifierAuth1",
    "InitClaimantAuth1",
    "RespEndedStep2",
    "InitBeginAuth",
    "InitFinishedKeyDerivation",
    "RespDoneSecOOBexchange",
    "InitSendCompRand",
    "RespWaitOOBOutput",
    "RespWaitOOBInput",
    "InitOOBchannel",
    "InitDoLegPairing",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem legPINio_secOOBio_auth_init_proof : legPINio_secOOBio_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINio_secOOBio_auth_init.deep rfl (by decide +kernel)

theorem legPINio_secOOBio_auth_resp_proof : legPINio_secOOBio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINio_secOOBio_auth_resp.deep rfl (by decide +kernel)

theorem legPINio_secOOBio_weaksecret_init_proof : legPINio_secOOBio_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINio_secOOBio_weaksecret_init.deep rfl (by decide +kernel)

theorem legPINio_secOOBio_weaksecret_resp_proof : legPINio_secOOBio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINio_secOOBio_weaksecret_resp.deep rfl (by decide +kernel)

theorem legPINio_secOOBio_double_impersonation_proof : legPINio_secOOBio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINio_secOOBio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_LegPINioSecOOBio

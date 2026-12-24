import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_LegPINiSecOOBi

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
    "InitOOBchannel",
    "InitDoLegPairing",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem legPINi_secOOBi_auth_init_proof : legPINi_secOOBi_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINi_secOOBi_auth_init.deep rfl (by decide +kernel)

theorem legPINi_secOOBi_auth_resp_proof : legPINi_secOOBi_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINi_secOOBi_auth_resp.deep rfl (by decide +kernel)

theorem legPINi_secOOBi_weaksecret_init_proof : legPINi_secOOBi_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINi_secOOBi_weaksecret_init.deep rfl (by decide +kernel)

theorem legPINi_secOOBi_weaksecret_resp_proof : legPINi_secOOBi_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINi_secOOBi_weaksecret_resp.deep rfl (by decide +kernel)

theorem legPINi_secOOBi_double_impersonation_proof : legPINi_secOOBi_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINi_secOOBi_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_LegPINiSecOOBi

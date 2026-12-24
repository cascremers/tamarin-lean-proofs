import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoLegPINo.Theory
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoLegPINo.BluetoothBredrLegPINoLegPINoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothClassicPairing_LegPINoLegPINo

/-- Without a common confirmation, these facts and actions cannot occur. -/
private def missing : List String :=
  [ "InitRecvMsg",
    "RespRecvSendMsg",
    "InitiatorFinishedLegPairing",
    "ResponderFinishedLegPairing",
    "InitLegSentMsg",
    "InitClaimantAuth2",
    "InitVerifierSendAuth2",
    "RespVerifierSendAuth2",
    "RespClaimantAuth2",
    "InitVerifierAuth1",
    "InitClaimantAuth1",
    "RespClaimantAuth1",
    "RespVerifierRecvAuth1",
    "InitBeginAuth",
    "InitFinishedKeyDerivation",
    "RespFinishedKeyDerivation",
    "RespBeginAuth",
    "InitSendCompRand",
    "RespSendCompRand",
    "InitDoLegPairing",
    "RespDoLegPairing",
    "InitUserProceed",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem legPINo_legPINo_auth_init_proof : legPINo_legPINo_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_legPINo_auth_init.deep rfl (by decide +kernel)

theorem legPINo_legPINo_auth_resp_proof : legPINo_legPINo_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_legPINo_auth_resp.deep rfl (by decide +kernel)

theorem legPINo_legPINo_weaksecret_init_proof : legPINo_legPINo_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_legPINo_weaksecret_init.deep rfl (by decide +kernel)

theorem legPINo_legPINo_weaksecret_resp_proof : legPINo_legPINo_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_legPINo_weaksecret_resp.deep rfl (by decide +kernel)

theorem legPINo_legPINo_double_impersonation_proof : legPINo_legPINo_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_legPINo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_LegPINoLegPINo

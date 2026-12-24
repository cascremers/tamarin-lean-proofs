import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCLegPINo.Theory
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCLegPINo.BluetoothBredrSecNCLegPINoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothClassicPairing_SecNCLegPINo

/-- Without a common confirmation, these facts and actions cannot occur. -/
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
    "InitUserProceed",
    "RespSendCompRand",
    "RespDoLegPairing",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem secNC_legPINo_auth_init_proof : secNC_legPINo_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPINo_auth_init.deep rfl (by decide +kernel)

theorem secNC_legPINo_auth_resp_proof : secNC_legPINo_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPINo_auth_resp.deep rfl (by decide +kernel)

theorem secNC_legPINo_weaksecret_init_proof : secNC_legPINo_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPINo_weaksecret_init.deep rfl (by decide +kernel)

theorem secNC_legPINo_weaksecret_resp_proof : secNC_legPINo_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPINo_weaksecret_resp.deep rfl (by decide +kernel)

theorem secNC_legPINo_double_impersonation_proof : secNC_legPINo_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPINo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecNCLegPINo

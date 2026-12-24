import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecNC.BluetoothBredrLegPINoSecNCFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothClassicPairing_LegPINoSecNC

/-- Without a common confirmation, these facts and actions cannot occur. -/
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
    "RespUserProceed",
    "InitSendCompRand",
    "InitDoLegPairing",
    "InitUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem legPINo_secNC_auth_init_proof : legPINo_secNC_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_secNC_auth_init.deep rfl (by decide +kernel)

theorem legPINo_secNC_auth_resp_proof : legPINo_secNC_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_secNC_auth_resp.deep rfl (by decide +kernel)

theorem legPINo_secNC_weaksecret_init_proof : legPINo_secNC_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_secNC_weaksecret_init.deep rfl (by decide +kernel)

theorem legPINo_secNC_weaksecret_resp_proof : legPINo_secNC_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_secNC_weaksecret_resp.deep rfl (by decide +kernel)

theorem legPINo_secNC_double_impersonation_proof : legPINo_secNC_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPINo_secNC_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_LegPINoSecNC

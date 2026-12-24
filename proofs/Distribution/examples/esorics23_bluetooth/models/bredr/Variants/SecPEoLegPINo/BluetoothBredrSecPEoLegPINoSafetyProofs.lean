import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoLegPINo.Theory
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoLegPINo.BluetoothBredrSecPEoLegPINoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothClassicPairing_SecPEoLegPINo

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
    "InitSecPESendRandom2",
    "RespSendCompRand",
    "InitSecPESendConfirm2",
    "RespDoLegPairing",
    "InitSecPEEndPart1",
    "RespUserProceed",
    "InitSecPESendRandom1",
    "InitSecPESendConfirm1",
    "InitUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem secPEo_legPINo_auth_init_proof : secPEo_legPINo_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPINo_auth_init.deep rfl (by decide +kernel)

theorem secPEo_legPINo_auth_resp_proof : secPEo_legPINo_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPINo_auth_resp.deep rfl (by decide +kernel)

theorem secPEo_legPINo_weaksecret_init_proof : secPEo_legPINo_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPINo_weaksecret_init.deep rfl (by decide +kernel)

theorem secPEo_legPINo_weaksecret_resp_proof : secPEo_legPINo_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPINo_weaksecret_resp.deep rfl (by decide +kernel)

theorem secPEo_legPINo_double_impersonation_proof : secPEo_legPINo_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPINo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecPEoLegPINo

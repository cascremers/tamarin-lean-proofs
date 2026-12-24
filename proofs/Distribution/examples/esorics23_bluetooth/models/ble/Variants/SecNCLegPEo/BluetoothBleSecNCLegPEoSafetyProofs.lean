import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegPEo.BluetoothBleSecNCLegPEoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothLowEnergyPairing_SecNCLegPEo

/-- Without a common confirmation, these facts and actions cannot occur. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "ResponderFinishedLegPairing",
    "InitSecExpectKeysize",
    "RespExpectKeysize",
    "InitEndedDHKeyCheck",
    "RespSentRandom",
    "InitSendDHKeyCheck",
    "RespSentConfirm",
    "InitEndedStep2",
    "RespDoLegPairing",
    "InitUserProceed",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem secNC_legPEo_auth_init_proof : secNC_legPEo_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPEo_auth_init.deep rfl (by decide +kernel)

theorem secNC_legPEo_auth_resp_proof : secNC_legPEo_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPEo_auth_resp.deep rfl (by decide +kernel)

theorem secNC_legPEo_weaksecret_init_proof : secNC_legPEo_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPEo_weaksecret_init.deep rfl (by decide +kernel)

theorem secNC_legPEo_weaksecret_resp_proof : secNC_legPEo_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPEo_weaksecret_resp.deep rfl (by decide +kernel)

theorem secNC_legPEo_double_impersonation_proof : secNC_legPEo_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_legPEo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCLegPEo

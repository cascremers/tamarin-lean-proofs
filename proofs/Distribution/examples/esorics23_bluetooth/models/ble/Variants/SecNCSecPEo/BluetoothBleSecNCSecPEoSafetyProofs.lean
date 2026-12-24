import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecPEo.BluetoothBleSecNCSecPEoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothLowEnergyPairing_SecNCSecPEo

/-- Without a common confirmation, these facts and actions cannot occur. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "ResponderFinishedSecPairing",
    "InitSecExpectKeysize",
    "RespSecExpectKeysize",
    "InitEndedDHKeyCheck",
    "RespEndedDHKeyCheck",
    "InitSendDHKeyCheck",
    "RespEndedStep2",
    "InitEndedStep2",
    "RespSecPESendConfirm2",
    "InitUserProceed",
    "RespSecPEEndPart1",
    "RespSecPESendConfirm1",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem secNC_secPEo_auth_init_proof : secNC_secPEo_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_secPEo_auth_init.deep rfl (by decide +kernel)

theorem secNC_secPEo_auth_resp_proof : secNC_secPEo_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_secPEo_auth_resp.deep rfl (by decide +kernel)

theorem secNC_secPEo_weaksecret_init_proof : secNC_secPEo_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_secPEo_weaksecret_init.deep rfl (by decide +kernel)

theorem secNC_secPEo_weaksecret_resp_proof : secNC_secPEo_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_secPEo_weaksecret_resp.deep rfl (by decide +kernel)

theorem secNC_secPEo_double_impersonation_proof : secNC_secPEo_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secNC_secPEo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCSecPEo

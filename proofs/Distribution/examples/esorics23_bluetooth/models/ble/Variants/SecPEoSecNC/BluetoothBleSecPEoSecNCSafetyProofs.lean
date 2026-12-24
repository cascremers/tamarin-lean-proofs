import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoSecNC.BluetoothBleSecPEoSecNCFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothLowEnergyPairing_SecPEoSecNC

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
    "RespUserProceed",
    "InitSecPESendRandom2",
    "InitSecPESendConfirm2",
    "InitSecPEEndPart1",
    "InitSecPESendRandom1",
    "InitSecPESendConfirm1",
    "InitUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem secPEo_secNC_auth_init_proof : secPEo_secNC_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secNC_auth_init.deep rfl (by decide +kernel)

theorem secPEo_secNC_auth_resp_proof : secPEo_secNC_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secNC_auth_resp.deep rfl (by decide +kernel)

theorem secPEo_secNC_weaksecret_init_proof : secPEo_secNC_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secNC_weaksecret_init.deep rfl (by decide +kernel)

theorem secPEo_secNC_weaksecret_resp_proof : secPEo_secNC_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secNC_weaksecret_resp.deep rfl (by decide +kernel)

theorem secPEo_secNC_double_impersonation_proof : secPEo_secNC_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secNC_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEoSecNC

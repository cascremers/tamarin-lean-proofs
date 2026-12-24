import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoSecPEo.BluetoothBleSecPEoSecPEoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothLowEnergyPairing_SecPEoSecPEo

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
    "InitSecPESendRandom2",
    "RespSecPEEndPart1",
    "InitSecPESendConfirm2",
    "RespSecPESendConfirm1",
    "InitSecPEEndPart1",
    "RespUserProceed",
    "InitSecPESendRandom1",
    "InitSecPESendConfirm1",
    "InitUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem secPEo_secPEo_auth_init_proof : secPEo_secPEo_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secPEo_auth_init.deep rfl (by decide +kernel)

theorem secPEo_secPEo_auth_resp_proof : secPEo_secPEo_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secPEo_auth_resp.deep rfl (by decide +kernel)

theorem secPEo_secPEo_weaksecret_init_proof : secPEo_secPEo_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secPEo_weaksecret_init.deep rfl (by decide +kernel)

theorem secPEo_secPEo_weaksecret_resp_proof : secPEo_secPEo_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secPEo_weaksecret_resp.deep rfl (by decide +kernel)

theorem secPEo_secPEo_double_impersonation_proof : secPEo_secPEo_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_secPEo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEoSecPEo

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoLegPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoLegPEo.BluetoothBleSecPEoLegPEoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothLowEnergyPairing_SecPEoLegPEo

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
    "InitSecPESendRandom2",
    "RespUserProceed",
    "InitSecPESendConfirm2",
    "InitSecPEEndPart1",
    "InitSecPESendRandom1",
    "InitSecPESendConfirm1",
    "InitUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem secPEo_legPEo_auth_init_proof : secPEo_legPEo_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPEo_auth_init.deep rfl (by decide +kernel)

theorem secPEo_legPEo_auth_resp_proof : secPEo_legPEo_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPEo_auth_resp.deep rfl (by decide +kernel)

theorem secPEo_legPEo_weaksecret_init_proof : secPEo_legPEo_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPEo_weaksecret_init.deep rfl (by decide +kernel)

theorem secPEo_legPEo_weaksecret_resp_proof : secPEo_legPEo_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPEo_weaksecret_resp.deep rfl (by decide +kernel)

theorem secPEo_legPEo_double_impersonation_proof : secPEo_legPEo_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    secPEo_legPEo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEoLegPEo

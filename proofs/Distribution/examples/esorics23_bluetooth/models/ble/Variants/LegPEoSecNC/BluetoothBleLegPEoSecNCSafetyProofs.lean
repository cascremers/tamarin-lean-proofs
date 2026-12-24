import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecNC.BluetoothBleLegPEoSecNCFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothLowEnergyPairing_LegPEoSecNC

/-- Without a common confirmation, these facts and actions cannot occur. -/
private def missing : List String :=
  [ "InitiatorFinishedLegPairing",
    "ResponderFinishedSecPairing",
    "InitExpectKeysize",
    "RespSecExpectKeysize",
    "InitDonePairing",
    "RespEndedDHKeyCheck",
    "InitSentRandom",
    "RespEndedStep2",
    "InitSentConfirm",
    "RespUserProceed",
    "InitDoLegPairing",
    "InitUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem legPEo_secNC_auth_init_proof : legPEo_secNC_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_secNC_auth_init.deep rfl (by decide +kernel)

theorem legPEo_secNC_auth_resp_proof : legPEo_secNC_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_secNC_auth_resp.deep rfl (by decide +kernel)

theorem legPEo_secNC_weaksecret_init_proof : legPEo_secNC_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_secNC_weaksecret_init.deep rfl (by decide +kernel)

theorem legPEo_secNC_weaksecret_resp_proof : legPEo_secNC_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_secNC_weaksecret_resp.deep rfl (by decide +kernel)

theorem legPEo_secNC_double_impersonation_proof : legPEo_secNC_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_secNC_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoSecNC

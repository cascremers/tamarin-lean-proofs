import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegPEo.BluetoothBleLegPEoLegPEoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsConfirm

namespace BluetoothLowEnergyPairing_LegPEoLegPEo

/-- Without a common confirmation, these facts and actions cannot occur. -/
private def missing : List String :=
  [ "InitiatorFinishedLegPairing",
    "ResponderFinishedLegPairing",
    "InitExpectKeysize",
    "RespExpectKeysize",
    "InitDonePairing",
    "RespSentRandom",
    "InitSentRandom",
    "RespSentConfirm",
    "InitSentConfirm",
    "RespDoLegPairing",
    "InitDoLegPairing",
    "RespUserProceed",
    "InitUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closedExcept deep missing
    Bluetooth.Functionality.confirmRules = true := by
  decide +kernel

theorem legPEo_legPEo_auth_init_proof : legPEo_legPEo_auth_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_legPEo_auth_init.deep rfl (by decide +kernel)

theorem legPEo_legPEo_auth_resp_proof : legPEo_legPEo_auth_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_legPEo_auth_resp.deep rfl (by decide +kernel)

theorem legPEo_legPEo_weaksecret_init_proof : legPEo_legPEo_weaksecret_init :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_legPEo_weaksecret_init.deep rfl (by decide +kernel)

theorem legPEo_legPEo_weaksecret_resp_proof : legPEo_legPEo_weaksecret_resp :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_legPEo_weaksecret_resp.deep rfl (by decide +kernel)

theorem legPEo_legPEo_double_impersonation_proof : legPEo_legPEo_double_impersonation :=
  Bluetooth.Safety.of_no_confirmation deep missing displaysDiffer closedMissing
    legPEo_legPEo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoLegPEo

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegOOB.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_LegPEoLegOOB

/-- Each rule producing one of these names requires another name in the list. -/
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
    "LegOOBChannel",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem legPEo_legOOB_auth_init_proof : legPEo_legOOB_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEo_legOOB_auth_init.deep rfl (by decide +kernel)

theorem legPEo_legOOB_auth_resp_proof : legPEo_legOOB_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEo_legOOB_auth_resp.deep rfl (by decide +kernel)

theorem legPEo_legOOB_weaksecret_init_proof : legPEo_legOOB_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEo_legOOB_weaksecret_init.deep rfl (by decide +kernel)

theorem legPEo_legOOB_weaksecret_resp_proof : legPEo_legOOB_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEo_legOOB_weaksecret_resp.deep rfl (by decide +kernel)

theorem legPEo_legOOB_double_impersonation_proof : legPEo_legOOB_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEo_legOOB_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoLegOOB

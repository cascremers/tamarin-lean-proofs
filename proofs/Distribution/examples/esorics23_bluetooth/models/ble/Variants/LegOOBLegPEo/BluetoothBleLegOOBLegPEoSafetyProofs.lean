import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_LegOOBLegPEo

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "ResponderFinishedLegPairing",
    "RespExpectKeysize",
    "RespSentRandom",
    "RespSentConfirm",
    "RespDoLegPairing",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem legOOB_legPEo_auth_resp_proof : legOOB_legPEo_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legOOB_legPEo_auth_resp.deep rfl (by decide +kernel)

theorem legOOB_legPEo_weaksecret_resp_proof : legOOB_legPEo_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legOOB_legPEo_weaksecret_resp.deep rfl (by decide +kernel)

theorem legOOB_legPEo_double_impersonation_proof : legOOB_legPEo_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legOOB_legPEo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegOOBLegPEo

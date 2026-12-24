import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoLegPEi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBoLegPEi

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

theorem secOOBo_legPEi_auth_resp_proof : secOOBo_legPEi_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_legPEi_auth_resp.deep rfl (by decide +kernel)

theorem secOOBo_legPEi_weaksecret_resp_proof : secOOBo_legPEi_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_legPEi_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBo_legPEi_double_impersonation_proof : secOOBo_legPEi_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_legPEi_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoLegPEi

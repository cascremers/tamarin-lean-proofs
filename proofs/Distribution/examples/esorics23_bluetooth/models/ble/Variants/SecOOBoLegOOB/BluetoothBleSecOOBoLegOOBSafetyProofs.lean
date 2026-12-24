import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoLegOOB.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBoLegOOB

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "ResponderFinishedLegPairing",
    "RespExpectKeysize",
    "RespSentRandom",
    "RespSentConfirm",
    "RespDoLegPairing",
    "LegOOBChannel" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBo_legOOB_auth_resp_proof : secOOBo_legOOB_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_legOOB_auth_resp.deep rfl (by decide +kernel)

theorem secOOBo_legOOB_weaksecret_resp_proof : secOOBo_legOOB_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_legOOB_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBo_legOOB_double_impersonation_proof : secOOBo_legOOB_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_legOOB_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoLegOOB

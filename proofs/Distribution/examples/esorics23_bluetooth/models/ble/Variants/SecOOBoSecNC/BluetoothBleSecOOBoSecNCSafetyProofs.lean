import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBoSecNC

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "ResponderFinishedSecPairing",
    "RespSecExpectKeysize",
    "RespEndedDHKeyCheck",
    "RespEndedStep2",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBo_secNC_auth_resp_proof : secOOBo_secNC_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_secNC_auth_resp.deep rfl (by decide +kernel)

theorem secOOBo_secNC_weaksecret_resp_proof : secOOBo_secNC_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_secNC_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBo_secNC_double_impersonation_proof : secOOBo_secNC_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_secNC_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoSecNC

import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecPEi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBoSecPEi

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "ResponderFinishedSecPairing",
    "RespSecExpectKeysize",
    "RespEndedDHKeyCheck",
    "RespEndedStep2",
    "RespSecPESendConfirm2",
    "RespSecPEEndPart1",
    "RespSecPESendConfirm1",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBo_secPEi_auth_resp_proof : secOOBo_secPEi_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_secPEi_auth_resp.deep rfl (by decide +kernel)

theorem secOOBo_secPEi_weaksecret_resp_proof : secOOBo_secPEi_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_secPEi_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBo_secPEi_double_impersonation_proof : secOOBo_secPEi_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_secPEi_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoSecPEi
